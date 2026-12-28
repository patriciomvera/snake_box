import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 79791760605864921497911300))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 25840603750407))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119309428007063) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 97318121824393))) (.fork (leaf 101716168319113) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299827) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953))) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1712209))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 119311307415701) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129856716849) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033720928) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31c98ba4876942fc93ec984008bd842e0136c9840d8af024d9308ab0b55852ac3d5615fb0a238f302599336f10ee54d3263ffe173e9264c26d46c621f429464c2d44137130c984b185a0c55422ae10e714dd2611a616ca93a4c234c3966260895a4c9824109133498400879041482084918d887f424a930c290ba44e526100208490bc485d943f8217b89724c77542fe216b50ba68e9042a15324986008a1443d5616ab0bc0876441662156b0bb5852ac2b561f870bfd881424f1316ab0bc04ee2610021d1d05ea858842b3a1f8905258962611a617329cc4c944416d529898410856e2631308d304658240a7d1314ab0ab54ba2614ea1cf49b44c558c2fd60a1b0a5582eac2c8e0a4716008304c3ada0a929c44c7aac2d5528898f5c85b6261132c01054a482263c921db90adc876a416a12709846987d4a761326090fc44ac26135217e49984c5c0413e217489e84c234c10552d098f5482ee26a1317010ef88e4262b6217489484c738c2ba61e2a9084c7e442ad60b309704c5e443f9136098e6985e2a4c131e490bb4875a42e913209840085e842cc217009604c5a0c39c53409854a8abc44ee21c99044c82a9240130b1d05ee8e7c25fe3080104d0821842e013bf1847487fd412c21f8904da8b7c629661ed30b85497c65b6209ca9cf8c7f74152529f18bc08528428f121f18bec851e43a7209389b78c574c3a6526f18e8187a6429712af1858e858e43d7a17d89e78c200415a616731dd085c0271e31ff504b08d6c4436209b49fb8c55e416f20ae69bb8c7fd454e127718ab1875b4292615f499b8c292c2b392371858e8f9c43cba0b590bec828e411321cbd049c871e27ce30b1d0e6a85a642dea1edd0b1c4a9c67c422f211e508f1c62c661d3304698574c1496082b0ee58f98240e308d305254fec610020ad3045985c042fe2178895d8c23a412c235b11ed8cc6c410912db18b69822ca6b6308e904b087fd42fa129b18be88c6c67d6208b290d8c2c2c7d6316d304994bac611a609f29b58c5ef4187126b1858182a4a756316730b6c4aac62ed632d10ad5875b4596317fb0a8e4d2c62e420a489258c7aac10361fc89458c7aac2bd530b18e90874c2416315630bf58286c29560bab061d857ec148e0a950a8e824743ada2e509298c79a46ca20a950eb6824ec2a3a0bab0ffd4d8c6139616d305854e8c62f0214d11e184c8c62b3a16030fa14f0c62ec21d309618c89043f9134318ab18206c2c760bfb0a238a1443f92091d0f3482fb4152a1c9306094cf46389e1f91051f4f746172217910ac74d74667421c5a92e8cbd441662156b0bb5852ac2b5617eb0bfd891424da31eab0b1d82a5255a33d51054a4cb462ac6156b0bb5852ac2b5617eb0fc385fec3f920c1305f6824725ea30c010a908ef824ea31eb50b6c8ad463e1615d30f3948d463d560b6a9ea8c599418252d51860082c743b2a17950e4f82db42a3a21e1057a4b94628a60c129b28c558c17da1e69060982a543f0e14ab061d4b1463d560bfa9a28c2fb4182524518fe4859a41239285185fd8511c40a32c010a8e4fe46163a0a070ec38797477230a63055e8798a67230b1d0ab182ff410061c4f0ee7872bc12de15590f8c82c9410ca0ab90e3c8516c2956095a9948c283417bd22918f828236c39b614ab0f5585e6c14b615390f9c4824618020b1d0ff487b1c152e1cf7050782cdc15f20be11dc085f644a231eab0acd4e44610021e490b8085d2418420b690be84d8463d4a1d450b424e8462f460a631908c3004163a098705c3852ac2b5608ab04038766c3cba34c10fac828e44fc317611df0c5b842f012be18e2a875d267c308010f248784412221dd09af0c20043fa217d10b08857dc5dc121e199d082eea7dc314910ba44bb86297e2b6117b087d5c79412ae18f2585b4c145522e18fc38f386295615fa9670c2c642ff134e18600857ec668214ab0470827847b413f6185098304a5ec31d1d04b187d4c5ac22f2095b0c747412c61cb31f108b58611a61efd04fe8920272c30b1d0f6e877743cc5216185d2856e27cc320c116d04b9863a3a159d0fea8bd042c952a618f32825a264c308011a008792278c316330e998234c2ba60a4b04158772c418214bf13d04be8610021da1132049e862bee2da09dd0c76642db12ba18b0e8ce8615561dfa91d0c2aac29b53da1845585e025b431d1d04b18868413fa2aa114608738a43431d1d04b18750c2e861efd1d50c794c39c52aa18e8e8258c13fa3fc09e50c20043c9239210b80825443b4217d118e087da42e912f218e8e8258c3ea60ad304e98234c2da615d30b65828ac2a9624209c90c792438c23ec11090cc7042e913e218e8e8258c396616b30f598234c2da615d30b658792c3c56242190608738c3ca628c10ba18ff061506159c97e0c79243ffe081f0ba44ef0669821fd895e0c73a42dd21fc891e0c5fac103614ab0f558261c140e29c19a608798a63830b690aa885f427d831f690f8887f426d831eeb0af5852ac3d561f8705fd8f3065802091c9660c248c3cb934c1858e823f416fa1e5c9460c794c14061f429060c594c2d06174297a0c734c121537418524859242a122b418eb885e0266830b1d0afd82fec29561eab04558201c2bd6159b0f2e8592416fa2441051c4990638c217009d20c234c17152a418f1c856e26483156b1120c52ac2fd53c418b808b1062a9615d304e94910618020b1d046c87af42f020ac10b1c4be062c0609749bc0c2ca42a3927818bbe828e27703144716008ba0267030c010af58566c73021649056085f6273030c010b55857ac2f02090905244ba0616d6081b05fd8ea0616621d311940c24742a3a16690f9487f22690314ab0455492062d961d429c40c5494128a17e49840c55c42f0120818f4d8766c295615ab0bf5877ac3f921609052448c0618020b1d0e4c82a643cba080705038581c29561eab05d5855ac10361dab0e988c8063f9214d10bc04f0063c7209b89600c90042ac53401940085c024803155305a98304a50030ad30b6985acc2e91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d0b2c49a562c661533046987b4c10560c0b1a4c85f92692b08010b808596429a61cd30e39482563a3a1f5305698274c11a616d30ae9829cc2d960a2b0aa587b646932159d0a6e87d0a622b08010e8e8c0543fa208910b808e8563ea60ad304e98234c2da615d30b65828ac2a96349919184c0563a3a163314ec8234c2c06337093f2c5c043db21c410fe84cf9613fa1d4291f2c2c743b5632e505d587df43afa16070f2e4c7963f42170090f2c20042e021d610fa98234c2fa53ae5859487f2255cb34e9048e4cb96115616ab1364852ac3d5609870a238d3a450a130e58bf5852ac29753f6593b28739c2ef20ae693b2c23e439f21f0e95b2c200417e215f10b808c9843ea617691a324e5963ea60ad3046985b4c2e6616b31d844d9963f9215ed17d44e99614e616d89532c53e439cd326598d28200244cb17691e32c292c424a3465846982ec47e5138658f1085c0250cb15630609853b42b461d2304568298a4f4b162d0f1685afa574b0b1d0e5685474123a34e91ad2c75f43efa1e5c9cd2c548c3cb929a58f118da62634b1f531cd485c027d4b1cb30b598234c2da60a7305698ca962db222a584008747417323ba10ace8d2a42e0128a58ffa87d7a614b080104b187ffc2fe216890b80879542d6a0b4d1192c7a342b1a1e130b364d4963f1208490ef88fc62524b1d1d053e89e62424b1e4905258792c11a616d30b9985acc5989322584008747417420a610b808fb2413a60a7d0f3e8574c2a96159c97e2cc8245882227893e2c574c2a953bc58e8e8258c3dfa09fd05a14f7163caa09b496e2c7ec43caa309892e2c747444f2349904da87ad43e8608dd193c4db16152a0c3b0f1d852ac2b5639690bb582cc2598b17491304877c43f1138c58400879243a3a1e9504ca85654124e16570bb785adc113e159f047482584396a150b05858234c2da61cb305c5824cc2e9217d10ef882ea42e9932458a7c8263a448b1e490e5982e2c2e921ea905d487d32508b17331822c81c444f12045840087ffc11220a410a20859b43b192b858e8e87ffc2fe21dd50fc4827b413ca14cd0ba1854f42d4521858fd382a9c3d4e33e10b19824cc11a616d3052582c2c44f236789a42c2004136a1eb51b3c879543baa3c409f82c20043c921d1d04748801411a61633059985ccc2a1616cb1ad887f44136a1eb50610829042e02326104e987aa42ba61d890fc48552c14e209e51b3c859542e861d3d1730480163c921d1d0fa9872cc1496082b0ba48d26475f209330e998a7642da615d305858772c136a1eb50ba18dbe611ba1d3d0ace4ebe610021e491ad887f443ca21ea90b8082904288209b516f88762241f32b6117b08750c59923ca093bcc731c3e2e2b7995388cde679b2227891bcc58cc12661d33046985b4c2ba6382904598772c3f1209e505a14d9e63a3a09b50f5a8595464f315d50ace489e63a3a167d0e3e8567268f308010f24874746d72174f0b678771c132e0acf0ace8292c3c96154b101c8234c2da615d30fd8858cc2d6609d30b8085f445d731e510ba44dae610021e490e8e8bce43d2a099504938595c396a150b05858234c2da61cb30499884825e7308010f24874742b3a0a4b0f258552c11a616d30ae9858cc2e6616b304e98cf8479421f310458876224c7314d7055382b3c54e20c16911cc25842cc217a104738779c16ce17471f6482b9a40731e4905258792c2a9608d30b698574c2e6616b304e985d244c1232090ef88762253b316330e998234c2ba6082b0ee58ae624db30a7504fa4eb6618020b1d0ff4820642fb13cd985258792c2a9608d30b698574c2c6616b304e98f2825eb30c131bacc5db452b127598a7c87a3a76b337490e594ad66163a15630ad182e8c5ab30c130f2e8511c3d560a0694acc5fb42c3931598ab1822ac2d5614ab0f558591c288e39c8952cc2b6c4d3217a30a224f1662ada1fed05868773248b317830a5482144121930598b7587b6c108a14450bd1822224f331e7d0ace4ee6667520bde95cccd2643e8533998f558511a473315631428854743d5615fb1fc8852ac3c461f8706094fa662d5a1cad04db4da662b460c12934cc73ac15b6088904224ca6618020b1d0ff4828642a09349984b18594c754138999a148304a51330bb104244c266136a2df104244fc662fe21fb119304dc663ad21df10fd4876cc176608d30e6985ccc29a632090fc44e4662ab21478948cc560c38f13119842985fb242331fc90568874c25c331d6b0efd874c42cd21e1c950cc792410561e2b04698574c13661eb30ba48982460330bb10f14480662fda1e1c9ff4c7c643e712fe98bc882bd26fd33b8105da8efa63d560aba95f4c77b4615133e9861d878ec127614ab0ad582eac2fd6176b0ffd8ea0243d315ed06094fba655d20a95131485e143c460a629574c558c3e4a1e0506098568c14c534e98ab18798c2cc61f131874c5e4c182520e98ab1874c412d2176b05f6856ac18261e3b0f9282a527ad3164914588ee026ad30a990f2e495a6175616069cb4c3004115617eb10b4c5e0413221fc89734c22ac295608da9334c2c743a62156b05b5852ac3d56086b0b9d8566c2d420a390b5e828d240d30a950e328304a5f53176d06094dea615a208651dd4c7f242e4a0a9499d4c5fd4102d23a98f2487da416d217489ad4cdb04149125a99d5482002735308010e8e8258c16e60a4b0ace8aa843bfa3aa994c482ee255531d1d04b187bf413fa15429654c5a342a1934a98a8c87b6249531ed90b69859ca51532af10f2e4c2a62ada1fc89054c281c3cb93f298b99821225e531639157889ca629fa1e5c9d94c56ac2ff52b2985b68aac2665308bd104448ca618021f870a23852ac3d56156b0b5582cc442531d910bc04f8a62efa1e5c9714c24746c531ded0fe4498a62ac614650e3287f2418260a1b05d58291a685314ab0fc3490a63f8217009c14c792439660b73052585d2455421da5168449f263e0a3bc9846d8536c29560aab0bf587e1c14762bc118444e72615260c1294e4cfa241661) (ReplayFast.packedGroup 6 0x3ee90b78481f62ac6176b1968856ac39262cb09ddec7aac140e34c099dec740c3cb923bd845585fac64012dbd860082c742ad60b6b0a5587aac115608070acd828e42c721499044c87974457b08d90bc04f2f62d56159b051c858e43ab22acc945ece624166130bd85fa82f7a417b3dcd054a8db143c761cd10ad58b072567b1e491304821243f120bb10ba4877c457da167f0e3f8d262427b093904ad85c1c44d9363d8afd8d20459393a3d8b7d888f4647b0aab0e55488f615f616fb0a5582aac2ad61feb10a64a0f62a3a2135048e480f62ac617830ff28724c2a3a15fb0a558256c2e0e29189eeec558c18261665054a8ab743bf617fb0555856ac2bb6176b055285ca416612add8a8e8247411520bed132e4b3763ada151d0afd85fec295615ab0bf585dac3a620b3105688b82276bb0c01058e85e0c2c2a155316008211c433a0aab040c8306410ba155b0f838a4626cbb1f230531499764b3a1fc89d2ec78d42f692a5d8f558566c75b1225d8fc38291c29560bab0ab5857ec14363a80982ec558c2cca0b930bc9871e4123a3ce104ad4ae762ac608650ad18c5b27b3b1f2d0e5687efa6b3b1ff104c2496762fd60aa50a558276a633b3eed0f8b486763f0e14470523852ac3d560bab0ab585aac1436214c9e4ec7fc417112c9d8afd85fec295615ab0bf585dac4299209d8eaa879b439e92f1d8afd854726e3b21090f8749c763c9215650ad285e945439231d8e528edb27a3b0b6b16a685e441661251d969a824643db1291d8f0c85c02623b086d05894847612c60b7304158738c2d060ba505dc4a8763df217490ed887fe2783b14990f2e4b0762ed61d309a0ec2ca4509a0b309c0ec57ec68d9281d8f248258c3f8a1ef89ff6c79243ffe09ed0b5485ea42fc92bed8f2482aa4561123ed8fff87ea4119a16ec9af6c81b43ad62ab1055582db42f2228cc9f76c20043c921f31045882e2275db091d0a8e877b46cc922ed846287314105d2ced8ab187e1c2a8e39cc9c76cfcd43bda26c89876cba0471123bcc9fb6c5dac65a215ab04b68b2c276db176d05494adb63d56216c99b6c2a54525a3d6d861d8d2046adb27e10600495b62ac6163b0a238c5b6639a0a9490b6c5d6c3db609f90a224d9b6124a17489336c304c3cca0a949536cb0c41875326d84d88212244db16790a3c876f42b05346d84b68547248db20b10fe4829944a6224f49036c86b418013fad9cd68258a5f5b17eb040d8306c29561eab0ad587a6c28b60a07042d854e4635939ad85b9820ac689931ad93e682c72435b1d31059887344425136ad84158dd242e853aad858e8558c164a1f191496829942cca08650fe485fac10360a1b0a5587aac17561e9b046d85d6c140e0a471578857e418261e5d059187412525b0b1d054a8ef241876163b0a5587aac16b608070acd85f6455e216390aac879742bf209dd0e824c0b611a616330be84ff36163a159b05038bca24f9b1f19107a4ef3618021d3119da88f3639a217809ee6c299415a20a951bba874c2739b1c5306094a73639a61f3298e6c5294182521cd86008278411c217809b66c5b2c3e8526cd8a238eb365f5228509566c22642f0132cd845585aac29561eab061d8a144719b08a9054a4a3363c3614a89866c558c11521ca517a6c87a42c39374d8f558206a4e9b16710bc04ed36113217d895a6c5db43c3a151d059685fb25a9b0b6b040d884624a9b0ad10fe44e5362da61513040585f92429b0c010e9882cc439a20ad110b44e93618021d31059885c84118217809626c234c15e5344d8e71891362d0621609c26c7e441661284d8bb58eca42a39204d8600829242c920a09184049e361826096d0b0e4ae3612c614e30fd382f5c555215bf04e58da342da61c610f2a8fa36161609b49746c77bc4c71368d840085b2c13961dcb046985b4c2ba61f530e5982c2c3a6633f49446c20842fa1308d8b658272c11a616d30fa982c2c4fe93b0d858c82012561b0c0911864cc36475217d09186c7ffc3b421dd51a428542c161608d30b6982e2c28961ccb04e585d0c3d0609ed0e5185332441b15630b1d82fec152a1c930f0e4e0363ab20a389406c292c2a9608d30ae98542c13a627f597d08d21277eb0b590f2e4afd63baa1eb499fac5c045f4223a916fac7ad4184217d092fac30043a62156b0a55822ac3a3617810504825a24deb0a750f7a4ebd63e463f90957acd0c43d5615eb0524871a428d224f5848e82a5451eb1ffb05d5824ea41eb2af10b1c8b5d4117137758f1d856ac2ed53b758a3482a5256eb08f504e04cdd6163a14751cba8b5d63dba1e5c9abac71a41239257595a887b6272eb0b1d05da85af428e92175845585aac29561eab0f75857ec10361649113aceb942a393c758f9c852a43e320af0923ac2c742ac6178305718514c3c3a1f2905b687ce439722bb58bee85c0a676b1591059848ed62c9228b114284b6d62ac617eb0ff5852ac15560c3b0afd87f6c152a091d0a2982592756b22b50b1c4aad63fea2778995ac716c456b0aab04cd4f2d6115616ab0a5587aac2ad6081b059882e443f913f358ab185aac4d921eab0af68206c288e285117d487f225a6b08010f308c7924a6b08010ad0851842e01313593e28a492426b34c11a744f8d63dd615eb05f5852ac3d560bab040387e1c17f6178715d24d0d610021e490fa9872cc606b2eb90b80480d63a3a29250f6c8a7642e8616d915eac537467ab0b3d0ace48f5629760abb0b5d852ac3d5615ab040387e1c17f60b8715d24bb562be209a50e4249b563fea089e9d6ac3004163a1fc90bf58206c29561eab0fb58236c2d5617810ff48286465321d050e91853c276ab1cb30b598234c2da60a730f258a4943db125558a208562272ab08010f248fb041852170105f8856226cab0a2b1a4c499563dee1cfd112a4a956175616071a604895618020b1d0ff4820643dee0c390e568c1563d36159b0ecd8be5629561eab0ad587e1c17f6285105c38ab927b2b1d1d04b18557416ba0b430b418738c38ea1d1317c04ba563a3a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010fe4872242ce20aeb191e85e0277571eeb05f5852ac175608070bc38d3042cc525ab8a94824c273570b1d0f7582fac29560bab040385e1c7f1526ab858e822ac3b5614ab05d58261c2c0e3f8a9a55c58247e9524ab860085424619528ab9fa585e0261570c010ab18af2c101a2e2b0bc0828242a121fc90594874a42c3a0a951295c514c2fd9392b85f58e0ac17561d7d0bc38598a5c5715630b24829243ae216710fe4851a438d20a950b0e890ae392614ec9c15c2c743dd60beb0a5582eac100e17870f2e87df42cc52bcb9f1a8d12a67970b1d0455876ac29560bab04c38581c6b4a166298e5c5834770121cb8ec38a12c3afa16629b65c30043f0e14470523852ac3d560bab0f7585aac1436164905248c32e2f021e091fa5c59c43f912f4b86008261c170e17870a55856ac175608ab04038766c17d61781198982b042c91214b929a85b627c971e490a928e2043f86148504d287fe428e217489e25c25443d052c4b8a8485e0268971649142882ca46861284b858e8281c3b0e3f8b8f2e8598c13ba0a6293c5c52ac100d3b8b8f36875542a3a15fb0efd852ac155609bb05dd8ba2253170b1d0acd8281c3b0e3b0b1a6087974174616629545c56143aca1e849145c52ac3dd53c8b84328556467021eab0fcd8756c2c761479054a824e4114a208110f84ec2e163a33131a60820f43cc53d0b84b0823a43b11350b8e918298c74220b87047e82a642b56360a9705c75143909360b8ecd858e24c171d871d05cb1442c392a0b8fff859b4131a15549e05c5a4c39c52c0b8f018738a68170a2b0e714902e100223a91b46829043fa1200b8ec7877dc117e1cbf0e67874bc68e6086e99f9c258c2c2609130ec64b7ce10560a2b046985b4c2a1616cb0f258fbce48e617429779c7d4c15a608d30b6985b2c6caa1f429179c8ea43fa224f31a79c81143d2124f38f24858a418521d8c9879c7d4c4ae60ad29fb9c20043c921fff1a1a85c0412920c290fe0827b4131a14cd0e86495ce11a616d30b65828ac54e521738a8582c2c11a616d304158272c54e734990ba14c9ce1012366c9139cba0451620a489639c758c1205347384328feca48e71d1d04da8dbe43d6930738ace8720c39c53fb3859287c64525937b38400879243a3a09630474825846ba6368d0fa185d0c6e663c33046987d4c2fe60a4b0415880142e0209491059823747712159d0f5a8720c16161ce30fd28e532416708011c7887f0477e137338e8e8a4cc136a1eb5046e874f4771237d3188a8234c141615549499c542c1616170b046985b4c3da61f531002824cc296639550fe84f0ce3c921fd30b1985ccc2a161fd10424826d418521e750f484df4e10021d1d0fa98292c2e02159d05f88237477e135d399a4826d42a160b0b046985b4c400a09331f604db4e163a15630bfe8200c14f132d38e8e820ac145608d30b6985b2c3c9632309469c2c742f060bed0b34895b41272226c93a9c59e438f21f210b684cd4e18020b1d0b26829343fba21530a54873042eea0ad490a9c558c112617250b914d94e2b3a1c830ba14e94e3f32159c9529cf64c3f9217eb050d852ac175615fb052385474123a3fa30ab14fe4e3cda14d505264de4e163a31930ab14ee4e130e3e9316184ce4e3eb21e5c91c9c5e4c3f453d93860085aac2bd60a490b2482824568131938f618270c14c53e938ec385e1c3d560bab05fd82fac123a1c6905244f24e180234310f55853ac2bd6159b0503859242de20ac119894dc4e14c6166304ee87c8a562734030e714cc4e698216389189c516c38b614ab055585fac13d60a3b0fe48844e76ea0a489f09c229478261cb90e2d82aac13d61dfb1109cde042c913c138a9487ca42c92151d1628857aa502727e31809c27143d8a1e769ff1c558c15c6176d100c49f8e163a15631f718cd8c3d8609c30b3b85ffc2ea616ad17408298c3d561d869f71c2c7428ba1c5d0eff871dc2ea616ad174087aac2d5615eb052485924749a2f430ab585dac295615ab0bf585fec6aea1fc899b1c558c65863ec31dd187adc16be099f0ba98808c7702225d1eb487aac12e215eb0ec38fdb414921d31043487f242fd614ab0afd85474123a3fa384b6851341826179305314ee8e4d4617531600879dc3f7e1f870a23852b429561eab1eb4855ac3dd616ab1d26829224d4720a30f3b8793c3f7e14ad1dc08f5a43d562f430b55857ac56fa29029051c808c77021eab0b55857ac2b3639230b9b82e3c7ad20a4904b88fdb47499392386008c88c114a207d0e9882cc4676a17390bc087c842fb1322397e182e445e860b311eb4875ac176e0aab0ab68a332404708ad0b5682eda5f8721c305db822b47eda33e91876874c4152a0a690fe485fac5b6a14ab1c0e898a2438716ad14814fb0e18020b1d040c85fdc166e14ad10484cb0e18020b1d0f868f00c418608190b8782cdc2d5a20909061c76dc2d3e374297a1c54a46839374399218793c2ea616ad1dc08cfa47ad21eab054a85aac2bd60a491d26851a42ad6176b0a55856ac2fd617fb113a4c90e18023383160087e1c288e0a470a5587aac1756156b0b558286c3a620b3119da82e44640133838ab18820c3e920b910598855ac3ad6176b0a5582aac2b56179b057d87e1c38b61d070f1d85fec152a248305718ad324907156317818304c2a7224749041ca40c7e0716ad055f4bc0e2ac6219d1ea8882f2760715630ab585dac295615ab0bf587e1c3c76266d0fe44a40e77023d69157a87aac3f923cb50af585fac149214ab0ab58e93278071d15120182afa68071e030fa14900e5afa1d2d1dc08897471da1eab0a75857ac38f61d7b1f7e8b7f43d6e0b0d117e4b7f618023d6915be874a439021e8f059285bc27dfb0c010a40825dc166e08a5059285bc47ad122fd86008558c56fa17370a5282294182632d104d1857b43a6233b505e685c842f012b7d9eb4829243a52207d1d264b5f618021db70b568ee0467d2225d1eb487aac3a5214eb0b75857ac3b0e0a49103e874c4166208690b90823043912) (ReplayFast.packedGroup 6 0x84e969bc3034166135378fff8c4dc619a084e949bc9d4c180131378fff85c344c6e084e971bc7f746c6f15dd0f31498de2ac637bb0b0e85e4c686e0abf1b8982c72686f2c0711eb490de2b9e20f9048b4a0de18020a0d049882b543e021ed09bebc7e4c182527d78428852a277af09630e718c3246d5923d784b88cd4a7baf1f871b65852ac2a1239d78f758292253af17830a2882e4412193ed785ac89e025daf0b1d0ed18be1c61ae1e5c956bc201c140e16070a5587aac17561eeb040d876ac58d530d785118af1c14c53f5794ab8e95c78ae345711ab8ddc442ad335793b38cc9a46af0aa7061687a9a5aaf3a150e8e4d55e1802178117a58951a52af0bbf0616859fa42af16cf061682b3a5caf17df061687f7a4caf1cd305194e95e3bde0c2d0bf74c95e1156251b0e554f15e38fe0c2d0adf4d15e182e0c2d050b4e15e113e1e9f06168567a40af0801129a85c043c321ed893cbc755c29ae0c2d056b4ce5e157e2a971a644f65e2ce2164905f582eac2f0e16710b2487bac3bd614ab0ad58201c3b362c06954bc30046bce1f010b38859243dd609eb0af582fac29560aab0f5582eac2cd60afb040387e1c3c361e4705b5858ec10f60bfb0bc382a5462f638170ab182b8c758e1ea30b328c3ac72561f2905b68905c3da20930920bc5e0c12193817858e8558c1826176d0a548e5a477ce33e70f2e4ef9e1446396105494cf9e5fd61da31c95891625bcf1e230f824d79e2ac628271b7382b8c758e1ea31d5d879c4420d36e799938ce9c2ac638e71cc0874243d561efb05fd8511c5eb138e791338b99c2eda2f669073cee4416393f679e70822aa5ecf2d670a8489d9e69c20b7d1793858742b5609fb0bf64b59e1802178112b3c22ac3b5614ab05d587a6c130e3e469733c558c750e0c1304b887e1c451616489133c558c3ce216490f75827ac29560aab05ad87e1c29b615f91bd3c304c3c460b049dd3c2e2c11a6158a99d3c30042ac60a490f75857ac17d614ab0f5582eac1156147b04bd82bec3f0e0bfb0bc385e041826176d0b0e85fb43b4620a705318588c161920a78ed1830d42f992f278600826ac3b361781046c828e2664f0b1d0f2e8821c100e0c0705038581c2eda14ab055587aac17561eeb0afd85bec10361dab0b248f26c14912c278e8e85a742dbe2b8d048b4a09e163a1d9d1d638821c1446176d15e38d66c14c52bc797c38e584152631590b238791c128e14ab055587aac2fd6168704f58b86c408e16489d63c558c15c62f9b0fc985e4c152a163b049d87aac175615eb0ffd859241652161c9ba3c7aac4e8f159b05038c11a568f0a9519a3c30ec2c7614ab0f558201c508d25478455876ac29560bab0f4d8f91e2c0e2c069723c3004130e1d870bc3852ac3d560bab045582dac17d617811a58824c2508f159b1823c761c580d20478524892ac3f452f8786008261c2f0e14ab05d5822ac2d0e0beb0bc0829242a1209090fd14a61e2b561d9b051c4861e3afa1663043e8261c29561e069d43c2c742ac60c13104387e1c288e1d9d0a5587aac290e3af49843c5c841261208786008558c18261f8704238511c29560aab0f5587bac3d0e16ab1cc08a12c14922c4b0fd14841e2c923e078f75877ac17d614ab0ad582eac100e1d9b0bc38b01e163a34c11d858598c147217bd0f2e4801e39821ed49ffdc288c3efa1e629bfdc2ef43f6927fb8fdc854e277f715630bb68304c2cca153912fd87c3a6bf73ef30fa1497ee163a17830bb687ca45df62bb50f9c4bbee2ac6176d0f948304c397216650a9c48bee101a0bde9e7dc7aac69f52cfb85bc8205a69f70b6b052d858ec12621f390fdc82a527ef716dd040282d2c3da61ef29dbdcabd477752b7b8a7e8f8a266f7156305fd8511c68a2161c9abdc3004121214a1053c8259262f715630f75857ac6d8214ab0f558514c3f0e3acc993dc30046f7634311dc987aac29d615eb1f6d859247e361f01152985bc26f771d29045488ed2777715630fe48d0c4772617eb105887aac14c614ab0af587dec2bf616490a8e87c4c289a14ec9d5dcfcec3d5630eb0594855b42c9209eb05f582aac17561c870bc38d9727e7715eb05438761c2c92211b05314acee2ac6393b122d8a36c14c61f13152e8f16a72771fe5160d8558c10d21c69151d8224c3926260b05314a8ee2f0623db0f55853ac2bd61d870b248298c3c0a16f10a26858742bf614ab04ad85c1c57b72ced0a3c8760a47b715630bc18756c110e144705a3851e418261d830e294fb6e18020b1d0ab185aac2bd60a870ec38a12c2f0216490531876741126386a946dcad6c3d5615eb0524851a438d20a95147a8587256b7163b05fd82a543cd2161c96adcd94478b61eab0af58f64c14921469054a828ec12760aab05d5823ec3ff614ed0b0e4f16e2ac6163b0a23899b248b71d870bc387aac1756163b05f58844a5f37284b1cd587aac2c920b2918754ce6e2ac60c130fc38946c108d359b84c38761c2f0e14ab0f5582eac115617eb057d82fec17d61649052482ca4793724ab14ac4b26e2e86217318798da345f423dc4984dc7f0c6239209b8a3682c4a7e3716490f028298c130e14ab045585fac409a1fc89e8dc77b4179a0b8d0b0e4946e29560aab0afd85bec52b1211b84b887c8a7c372313045c4b86e2c922a1b05244986e409a1e710fe44a86e69563980990dc5d4c2ffd221b8f8c82c943a092c1b8524877ac2b561d9b1d6c4a06e164a084e980dc7aac2c76144710344bfae2ac60ae31bac49fae79c2091c9df5c5824121228aa99f5c2c943e3215049ef5c5a642f012deb84008852c4a6a0b450fe882b64388217189f75cf5ac4dd63bab052449bae180214a1050487f2416521d29187587aac2b360a071475cd304147130eb8ab1858ec17f61447054a8b9442c393b6b8ab58b6f466d714ab04038d3027ad70c01058e8bd2c2cc60a6304ee82df4698226ab040385e04295614871c354a9ae10021e6104da825043db12c6b8b24892ac1491246b85be8598a70d71d710ab887c8a60d7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e490ec982cac2e561f2b0e6985b4c2ba614d30559823cc3be617b30ba4857c43f5209850ac48aefc104216f90bd885c02950334fb0498822644799628184c38cdaca9017c8184b18264c2ea21fa8a640c566c76fd7481843885632a9030c01058e8558c130e0b870a55856ac2fb608070fc38766c18260a390b1c87294152a09653380c756416b23c1ebd80c21c43c5a6b018ac682124539a1d8aa980c57c43f1163018f16854fa860326d50ef35f4064d9a1562ae80cbd0c7ad16d018abc82de42aee09771d6c8539c114a0b911e7d8566a92031783040d8756c110e1fc90ac18299438f16e018b11825b438997601840d8756c3f920a650568859e2b40316030b0c85b72940309870bc3852ac175608ab0bf582fac58d56c018ed5895a43cb97401858e8566c140e3c1d0bec5e00676d6159104985a0064b7e0a6512b65c00676d60930a800c74745e3e40018b6c8dffc74a52fff8e3485fb26fff08010b6c8d2a4573d2bff8e598f1fc11a616031b664b7fe2ac6081b050d87aac17563f9105238a1da7dff0af9040b4bbfe2ac617eb050d852ac1756098705238a1dc14c52cff8bf58206c49ff14ab0f558ddfa51ff080d1faf4c3fe47821fc8907fc986c2c913f7f8ac785de4299d377f8f4d8261c76ff0a0716034adfe7b2609710fe448dfe3a6630150ae98720c3b9617429cbfc7de415f20ae698bfc2004429625351446825626cff36df0f55857ac3b0e21de993fcf81c657e0a489e3fc7474396616b3046985b4c2d961e4b1b29481fe10021fd105e88770411a127bf8fbc8733a777f08e90ac44aefe2b4a168499dfc7aac2d5621cc9edfc219410892dbf8af582aec4bbd25bf8ab18206c17f614470fe48bea42c392ebf8a558261a6d7f35a91428877b42eda1fc8995fc58244962298a9e5fc51cc13e616590e42492fe149a16cd0e244a2fe2cea090c985fc53e42d2d20bf860082c742d56159b055d8281c3cba39750bbe821d4106a1fbd0bc087b041871293f8f8b8b8fc4c7e09e51caf4b8fe3b121ee50bc4498fe2e6608b30a598234c2da61ed305258272c2e1635fa9c1fcde7c2ac5283f84088fd7a607f0c011c958872c67961eab052485924103609710eb88f77e3f920a090bc04d77e106a178092efcf97c2c920a4904b88b9ba43bf164904b88a94a5dbf209f0f314db7e2ac6081b05fd8511c50a2091d04b6855b4773d34df9f2f8fd7a49bf09630fff823342e9a1e9304f64fd7e7c6a23d5192f8592414921eab040d82fec50a2091d0594871a43f91395f85f28d2641056258918ce4f97e4cbe0c00972fc247416da3628932fc53842bc21780952fc7aac64bf0a070ec388a7a78bf156304038281c29561eab0afd8206c288e2851048e8de7e16da1d6d1dcfcd1443f912b9f8bcc85c02673f09630a7187e9c17ae2aa91dac89822733f0c0111f287d843dc217809f4fc234c2e66369f944c8d4924d3f1e19048c85c0410b2159c914fc2c74413e21cb0f31821d428ea0bbd0fee87972413f35a5058e4fc7e10e20b88978fc200417420a610b804ec7e163a156305d18568c7a3f1e5d05118304a6a3f1e490e778755c2e4e1748988fc24bc2f5e3e1f84388f2725c3f1fb10b804d87e11d22ff10fc44e87e18020b1d0fac85d64783f3deb0f2e4b07e163a1c99054c8ee3a703f3b931a1887aac2d5615eb0b248292454a626ef193d8f7bc409a3c929ef7c558c3f9217eb0ff5852ac155615fb0b7d824742b9a17930bf649bbe152a2af515364abbe2fce0bf50ff348bbe6e820c009e77cc93c15292cef859c82a5269df160d18e58f5a444e61eab0b55857ac749a2b7d0ab58abd458612b6f858e8566c140e3fcd1f6b8f0726adf080110a5894d42f3227e498b7c27541199216f849f85fd42e2d2e6f8600875c47b2617810fe4872842fd60bb50a55821345e39246f8ab1853b45e99286f98d78558a60df15631f578b33c489e1fc90bf587fac143614ab055582eac187615fb0b7d8291c152a31af8b328c93c4f193eaf858e8558c2f06262f0e34851a410d2352f1567858742bf61dfb0a5582aac1156179b04ad85c1c2bb6204d049c851e4154a16790ede82b8c2b05352f858e8558c2f060a9516ad830ec15c614ab0bcd884f24c5f0c010bc187f242fd61feb060d852ac155615ab0f4d830ec3ef615fb0f3582bac2ab61fdb0b7d87c1c10b609391f6782a5410ca16650e4485c846af63ed70ac14fb3e2ac61fe514278a4dc6232161c9567cf93c509e204d1a4087dea599f156305b88bd3c7b262d4f0f558724c3bb60aa497a7c7f242fd61feb0a5582aac13b615fb0b7d8953a5a9f1c691d058f64a4a9f156305b882a9415c6096d14ac4f93e2ac61c93142782a9439f60bab05ed4c93e4a5615629127c299451a60a95142785872489f2d5b04b68a36a509f242b0ab14c13e3a3a09630e718cb4c2e3a3bd70e674ee3e5e4e1e5c95c7c7d24576d338f858e87b742fba163896c7cafd42e01358f84068a23c100e0c0705038581c29560aab0f5582eac3dd60c3b0fbd857ec2df6081b0ed58592461560a489447cffdc3dd609eb0af5877ac17d6392b0a5582aac3d5615ab05d582bec3f0e1e1b0e9d858ec17f616bb0bc38a83c152a31770b388b03a541f156304548729461d2161c9607c558c16521d290b0e8c3ac2f262ed717f54ffde163a16490524859c4165209710e948a09c3cba1d7d177b852ac2a7614bb04c387b546ff61662977bc30042ac608ab0bf582bec495617810a508728441ee161d0bf68214c2f262186907bc77ec17f60aab0f55874ec15761ed50fda4cdde10021d1d128e8b4d42b3a16d90f6c8216452393177860082c742ac61fe50fc98304c7ff61e5d107382ef43afa16230f8987ed4400e14a8943bc788c182530778e8e8815c42962535042c87b641232159c95dbc558c672e1d29045485c94114a1ca50b2487bac13d615eb0ef582fac29560aab0f55856ac1756147b040387e1c3c361d3b0b3d8721c17f61d9b0bc38304c6a6e15631e9b858742f26392b055f4f4de3ffe) (ReplayFast.packedGroup 6 0x16dcb6d8c7474181209850acc829643fb25a010ace566c6180221cd35288ae3c14922e2b1eef506c611561dab0a5582eac130e16072b8855ac612c6541119049b244b7021e0316f98738ae5630b790fab8a9c4cfa24f310f50825843b6e1ec5399882afc89630c010b569a9442c922567167f872c44c362b8f193f821bc128a1d2ea798d774447521cb30b598234c2da6150b0b658792c6bf573318f50825845f421f530a6982b4c61e608d30e6985b4c2c661ff30bc58712c159616b311d482f443b6e0abf060085ab4d4a256310e5885922ac631e4904b18558c2d5a6a5135608592414922b8f12b38b3fc668e1eab0f7887f2449560bfb0e54851a438d21749054a8587414521c930bf28fbac2b2608a30e9f87a0c7fda15d50a6659f4617ca34990415828ac11a616d30b1982b4c5f4217d0a1e8c261c2c0e5ca0aee8d74842fa16dd1858e822ac3b5614ab05d58261c2c0e34c10f2e8598c3d461da312b69a00414ca324eaf68c558c3cda58c0a768d5c44182d76d185069534413ca0be51a4c820ac145608d30b698542c15a632910fab8235c157e54112328876daa9a36651194887d5c11ae7d51252899d442dca5251055f921443a8a17451904821bc3a5e491104da59d463b1e0abf24289924486a2157915b08bd844c125410a1a8d3f84399d7d518a8585c2cf62208d30f69855e42bca0b650b72872cc29661ccf0ec792944157e1e4927f087a8417c21db73ab08952410916651bd288ca428ca315c538285e94694a208d73c285a9462d5a3e06a528c2714157d7251b61090942a4a32ef30f019b14284a31d1d3810957042b396c5184b182b4c5aae30f30b698720c68157851a1089ec44e72248518edb9c14618020be1055f85ab4d5822cff19a38f81c4ace2b8f052487aac3f9214fb05fd82824854173918fab99244157e66910ec78edace32208ad0e96854fc3a7e14551a42852d4641215d516ab5c64659fe334713a38959c3d56171b0fcd8756c110e1447354859a462e8a1d450e979544410dd6a91b6488780c3b1e4ea10e678c13c5ec25b812a085b2463e862ef30b6589d24a82164918f508d5b4136a08ab0b55876ac28aa14ab0f5582eac2a7e09870a238581c157e571184568d3049d814711b9608598af6231d1d04b18542c16162173046985b4c1496082b04e587d0c2c061e03183955446922209b50f50859842f423ec910055244628aa0a550a9f822b43a467a111ab6822ac3b5614ab05d58261c2c0e29c0bd08d88443a7e721117908802ae423080119048b63ac42317a31a85508462af215e505b2853942dca7011055f550461002320904da87ad438aa0a551dc485c02e0231ccf0fab8763c9fc20be10edb9d584a3c14fe1b2308edac8b420ad10532824c4c7c21eab0acd8281cdd425da0b1f0c5c6c3f361d5b0b1d8221c288e4ea1054a822ac3b5617390a5582eac3d3616071989547863c9209630f508d5b42c620a310455872ac2d5614ab055587aac2c36145b061d8541c1636155b0f838206c3f36144735b087f2414ca28d304b482a544ada1ef1059285a4c3f121d2f0b9987ccc11a61cd30e59820ac2b6617490e71876c438da1e28b5b0c7924105208a50ba482a5439663bfb0469852a42e66326cbab0c792412c615630e5482524c8c21ea11ab6822ac2d5614ab0f55830ec103614470fe482294152a166527c08304c2be20a130fc485ccc11a6082b21208738c39da0aed3400874b43a7d546195db87f22c8c33b6b22d087f24114a0b91049887344bb421eab048d87e6c14b6163b05838511c870234fb054a822ac4ace089913fd8efec295608ad0b5687dac78e95da1860085aac2b360a070bc082264662545a1858e85fac103614ab0f5587a6c140e34c11989828e429323bf4b750cd30470194ea18600902842cca0a95045287f2415a228d304b4824c4f0020b3914f850a865c561780be50ccdec3f915ca19a6097b02d9431f910a9882b4414ea1fc9045282db42952151d0f7a82bd43a06178d0b6a502862ac60c1312b68529414ca43810fe455c8676d6384cb390c53e4138d4721858e882fc29fa0c3d0a3a52c863d5634310fa49b504fa0143218f0188dfc39c55d218b19824cc3a6629d9046985b4c2ba60a4b05858772c7de549218ff887e22e2432b7f0b24544862b8a3f5eb090c234c10563498bf10ce67c47aa2a5f1740538862c6609330e998234c2da615d30525859cc3b962034b910c3004288e219d0f5587b843ec22788b610c7474f0421f4312648272c15ba24a8bc10c747411ba14dd12ba826d2e0431d1d3fe0874f4167a2750bfe0c74742e86217304e587ad42da608bd1d5851f062b221780bde0c5474b783383f048e5af0618020b61057085e02a78316210b8058f06298a16c504175f70641ce1ebd0e91885b29b8316731a548f3c2ab83080105258552c11a615d305398542c13a616d930e0c7ad454d63864bf60df4043f915ec18b319bb06cd821e62a760c598ce5821e62ab60c25c47bbd66c1858e8558c13461da31e8f5ab062d5621cd13a35cb06163a156304918588cf9831e5d0f518304ad9830c010ae08f12c2f020b43044c8300c157158c18b0e877b42bda1fc906098c3342c4626b0bfa0c2c74140e1d870b318798c3b462cc0b3a0c5fc45c3d474199729ed066ada5d40ada0c792414961e4b046985b4c3fe616b313048c722ba8337471dc05b50647aa325f0f55858ec3df60bfb142882474115215ed1e775c506114a0a94a8a0ca4dc114a0938a0a0cb02c16857e4185f385834293d6e4184c382e1c295615ab0403981028c8314ab0f4d854ec297616390fda822643da96241abc0889e284831e490e59876cc2e9215f10fd45d1062ac63347054a8729418261f87127f8511a90831ef1171f5c10645c2151ca820c2e8c148960418ecd901066982628119899be06743e0a38a7c0c21bc10ca1cceabc0c552c424a47818ae99ee0613a63208adc0c57944c1216b315ff85b4c3c962278a1c0c300417224a80aec0c764ceb0225890e955d6061002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd13a00828e4397a1e78b72cc78e442394e59845f85a7c157e1df735cc51966d332169f252c5696611321591055c52966bb321df7212c822fcb73142598ab182f8c2ffe17530b568de4c130e15870ec385e1c29560aab0f5582eac115617eb0475823ec2c760bfb05f58b8ac2c922e47130d854a42de15b99855f9ae662ea616ad35608cd1c59fe256723549bfc2bb330c0104c0854443a221c6704b38759c2ea616ad2b945a6661802609904c0856042a221d110be48719c12ce0ac70b53824c4641216610a2a855ac16d61f5305698274c29561eab046985b4c2ba61f870fe98542c3916148b0aa59306458021d6704d3874b44e8d60998edb8c8242cc21f5305698274ca4a208d30b698574c2af215e50b7287f4c2e66150b0e458522c2a96169f288c8283c121e1d0f0b8785fdc2ea61455260c8203c3a5a4a68a88cc22fc9c321cbf055f85d4c8d524a68a70cd8864b4321fbf2a0c858543a2a47e8ad0cc5d4cb0327019260c85154e83162198bff85efc3a5a14550f3f93066903214b4ba0cc7afcd6d154198a2a852d490320abf2c0cc74b410fe6cc8a40cddfa43a3970198e8e87b3c3f9e0acf0e969b32428aa14b53bf4c575438ea57f10ace51fa6397e4be90fe7977a4159d4be9bef487efc3d7e0b8f0ba993f82fbd30abf2ef4c5d4c3a5a0a95061d858ec3c7614ab0f55856ac115608070acd8d30466260a39160f8e87ccdd2094f0b678f87c2a9d66e9860099c0416397ae9854782c742f061f19045c85c0cd9d21ddd04cd88e8444356ce98bc18ce3c2e0574e98bc1851e42cf20b590ac15e3a6113215910f9c5a3a6d49209790abc857943bca0b650a7285b94819277092bb45dda6295a7120abb4d2944157e53690b56822b496d16b69a7f082e3a96d3153f3634876daa6d308d723548729c397e7c690b4f9a9a415ce1ce70a8b8579c29ce6bf113a38cd1c4ace2cff0e3a87aac1116148b0a7d82fec11a616d30a8582b4ca82259b10fb35a9a6117e4a69b134873dc668e6ea8b134c77dc86a21d8ebe34c5a7c3bee4868b634c5154136a150b0b858234c3da61f530e59852ccbb914869add482b9c39ce15170af39afc438ea088b0a458234c2da6150b056995044b2115ba9858e8558c6ada08ab0b55876ac29561eab05d5830ec130e14470b039baa4a3520bfd0bfe8200c3b9e68a90e27546a6698274c90b318798cad521cceb754c558c104a0c25054a55aa6cd826dc90ec751aa62ac615ad0ed68769c141e179f05bf87dfc2c2e161d0afd82fec29561eab04558d5b44e8d44a98f8c82c947c3558a991e6824c2d1530a5b3b008229417221cb8b054c7aac14b540a98fc4994a410915f298600829242c922e2b2b6055ca61262235113a351ca62ab23dbebd94c7efc3f12084904d89a4a4ca521eaf0f8c82c94755a336d1ab682994496216aab294c20043c921db10bd88cc22d2531e490414822942ada0b910ba4852a42be21e1b05b782aac10ca0a3b054a518a612da162304a6568a62ac60be11d6c9b4043d36159b0a5587aac2fd649013b0087f2417262b3ab214c281c69827f40bc14c2f847c0e1c48b414dab044ace2cff2ff8540a69fc2356d0455872ac2d5614ab055587aac28b60c3b0a838261c2c8e16fb0fcd8511cdba20a951dfd8ef9c61d55dc9b86487e22db93081b0fcd8756c2c7614fb0f7d82fec110e7ec930e49c7263f9251c985328a34ac3931f4904528f3bafd93156334008587415c6166538a0853b2cd93156315ce87e8c2cca1793054a85874114a284eb164c268c2bda1dccbe64c7cdc9fc21736b664c5b3c9fc2178eba64c5aac673241b0b264c20043c9217f11a845632672121700b464c21ec121a36deb864c20043c92564904245032610021e4904f4857a4392a17150bb38545c162e15e70b0b87d1c17ce14e70fb38af042fd6081b050d852ac3d560bab04c38281c148e46490a8585c2c11a61ed30b8b87d4c396614b32b8887e2410920c172b24c2ec45b8a3308a324c26d428aa4ed10b8b5a92610021d1d2928921246932082b05158234c2da6150b0f25826d43d6a1c55052a8567417aa1700a424c20043a3a09633d88826d43d6a14550e2a829542e020c210b108775417aa159d05258592c3c9608d30e6985b4c2d960bb3056585acc3e8617430f018c3243d063f650b498564c132608d724449d22413d215e90e4a87d9c2a2e0b170af38585c3e8e1717060b8285cad621d450ba28af04125a1ee70b7385e8c5dfd74898e53902242ea61dff0bff823fc3e3e4f08a444c79143d8a09c52b58879da811315ef045f82cfc397e6708a784d9c24ee131753055f55c262d56356cb384c77dc2d3e6c09055f87924ca121ee50fd485d24105208173a84822b43a5a16beba84cd0c4777a4740b284d5ac4404648512c84dd0243ecd6909840082de4a4a22fa12b049ec449e6209b50f5a82954ec130c210b805582617ca34990415878ac11a615d30b198542c3d661fd10f5a8524411223910b604ddb44e5620816ba04dab043d56081b0b1d853ec17f614472cd88959c83621ea1060b9ffc628aa09b4aff8ccd1cdfe31eab0a7d82fecb36157f18f248580c5f022be10b1487242d7e31e490e8e8258c3ffe4d710fb39cbc4136a1eb52a08871543ea614d305698274c72ca08d30e6985b4c2ba616cb0e2582cac1456154b0ace857543a7a173d04a18780c39c61d930ad487bb2e5e308010f248542c3a16170b04698734c3da61f530e5982a2c109614b30fc48212413626b710b8082fc413e21ee70ba4821943b620bb10b738305c3a461f19059289f22d6e308010fff829545b8a14410ad8875d42aea1e030536535c610021d1d058e8258c2d5a6ac10f558206c2c7614fb05fd8511cb36208ab0e55876ac836214ab055582eac182e1e9b04c387a1c2c0e14551a60826d42cc61e630a858742c11462b9d05e199b0411a61cd30f738285c3ea609f30525820ac15161d4b0a959b6c42e0263b10ace828f43f461e5d0b498548c39c616e70f018c26ac76308010b018af843882) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a7044082a04299216c924d282b1af8cb0b1d05038761c4396209f05d18e6943cc544658ab1856b43b5a1da704eb8283c2f3e0b7f0fbf820fc3f6e080d0ae2830742bf663c505fd51e962fd6081b0a5587aac297616ab29d2c281c8cf163a586008760417021cb1055885724106e1e370bab8225c101a15c51f1a87122934b15c511ea8f8d410221cfd2002829242c927ff9043a87aac3df60bfb0a238a144123a1d6d1a7482734182609870ac382e1c649e17930a5582aac2b561ceb056d85cec11d61d9b0e44878d42de21fbd061c8281428896f258e7e876d29e4b15c51bc98261c3b0e14ab0f55822ac17f63e5f0a8e82db47725632584ad8556c29560aab0afd87fac108e7bc0aa92c571410221cfd3ffc8713c29f23e131dc98798c895269850f9187aac150d6e258415830ac145608d30e6985b4c3f660a730e3982b4c3c9629252a9c588962c66612127105f0962b8a71c4ae12dd0942b6e15c5141f5d09678be209f3d4259096c04a1cf73c12c27dc166e080d0ae2820444ca950259ae887ce2c04b77c5055b856dc101a3c5f104f93312ef8b15c534e287bbc101a0a8f39e2853e4dd514bc5b6e285f42e78b0c3b0b1d98f1629561eab04558f97c80096dc58f248c70412a25ac514928fa94f38b3ec91f6085d22d38b4f3904069c7161022468530e2dab04668e2cff35288959c3d560a490b24853ec3df60bfb185556b1610021e490f258552c2da615d30b598274cb98b17491f6085c02998b0ab70e3b82cdc2b6e080d3d425e3163c921d1d04b1995142b3a163d0f1e82d0c2d961ecb0ae58772c11a61cd30f698574c39661f730415874ac2de60c0b0e998738c2fa2271d0bf28764c124a0ba90ba45951610021e4904b18292c3c96094b046985b4c3da61fd30b1985ccc15e61ff30b59828ac39e61fd10be88738c4e3a17e5049285d243d221ea912aa5f1163a3a1cad045695e14e08a22790ace8237c2c7a087105a1897c41091704585258792c2a9608d30b698574c2e6616b304e9902a2af0b096310118fa6444f20a4b0f258234c2da61fd30b1987fcc2b161f8b0b65828ac3fa20b430e718564c2fca09251a795a61610360bfb0a8e8247416da1fc91dc9871a43cc60a490f91827ac15561c86a342c53e42b1d7a85b8bc94fe2b50b15630571875b45ffe161ca942c3004163a15eb0b4d8566c140e1d8726408a12c14921e5d0f3187de4107a0c390a5087e1429b160858ab18873413c208ab0b55876ace99214ab0f5582eac3ed61eeb0afd8261c288e16070f318598c182666c10eb68587464ae1f490e3485bc438917905858787ffcb40a1d5f113c85c3c3bfe1f1f0f7f85ffc127e1e770eef87b14101a08112e0294fe2b40b1d5f0fff889e43dfe52058f3b82ab43bbd42058fec853e412ed5c058a4a8b0043f0e14472a02c52ac3d5614bb3a5c5e016163a156304918588c5ab17005840d82fec5cbe151ca002c2aec64bd7ff98f36875542a3a14751df482feaaff323d5192f87aac10360bfb048e857b43bda7ec0a9fcc203478be4bb928bc87aac15766a78a6fcc558c3cc616630b118c3a28bf315630af6877b418261fc90b1188c72a3f30b1d0ab194be43cc6166304918588c3cba2b5904038301c29560aab0afd87a1c4726161ca97cc2c74130e15870a5582aac28f608070b3d85c343cba09233c7cc2354389958f9845585aac3b5626ab0a5587aac175609870a238581cdd814f79b6bc889e2eef31e6d382095c42cef309c5363c822ac2956148704c387c8c3cc553798f3687554389943798ab18754c12a60c12b6bccc62414954d798400821243f1265290fe08c0b4396559798f16828b429bd4979921485622e2f36c7928bcc5aac4d921eab040d8511c707e2850a73cc2d0429e176798eaa8cdd4771566798562883fa8cf30b1d363c8adecd4f30c01058e851d410ea0b550baa9f1e66bbe1e5cae3ccbfac3f916c79a25c8300298f33e5f040685aac3d564bb8a23cc206cf94178798f24872d41616170b0b6987b4c126614b30fe882124185238c5058e9fd043b461e9f0f2e821c42a46162ea5dcc206c17f614472de08a14287730c01055f9ab04d4a23347167f87aac1492164905b5853ec17f62e2b1aab828242e4225ab0fe45fae62c1a5d011a775bae62ac60bfb0a2389e32ad731d750b14829b28d733b813d5cc7aacb5730abb3a5c5aae63c921cb305598234c39a616330b99828cc2fa24dd90fc45d2e68e423fccaa5cc7a8c3cb964b98e3682c4a89731ce10ef085e02b17308d30fa55a2e62aa26e58a45cdd324439970b98f559fd02a1731f1905929af62817308a50fe45fce613460c12af9cdf40468616f3984f493ce647ca34debb9cc57ec17f614ab0f5585facb67315eb3bb45ace679c2161ca59cc20043c9217d10fe88224429223034ae9cc792463823ee10fe85d4e62c1a0816aa9cd38e43db16539978f85b64f8721ed8ac9cc5834fc416939845585aac3b5614ab0f5582eac130e14470b03928e29c7308010e8e87f446ade307718bf871042e3a1718a51cc827c67961e63396099b04db917c39840087e2410920a210b2085c02a8731fff0fbb85dbcd5b2081eac1cc2a7c2bee66d8a41cc3004163a16ab0acd8281c662634c10fec85d643eb217810f2e875041682152311485af662ab20865054a830ec2c7614ab0f558201c2b363bc0a6ecc7aa411a175d985bb87fc43f122a8b3ceccbac42e6559d98bf58206c143614ab0f5582eac130e0a07052395c42ddb30c01058e96964a2b21780b36cdab64699146d9938485b2af5b31eeb050d9dda2d5b309ef3e6c52b6629f21c8eb96cc8ad429b552d98ba993f8485b374c91ab65f3663eae4cd8ae6cc2de412c2293ea66cda424d1d21ea10af796364f1b30af9153256366102e15e9046b929448cb21cbf060097564130215810a88874442f921c670498855ac16d614ab0f558201c3f0e1d87160095c443acd5d59859f939642d3e08bf3b849e5643b6d4559845697502f2b332092928855e4157e08ad2534545663ab2) (ReplayFast.packedGroup 6 0x1df734a68733c157e684d0a9f879b4115a51791ab690d362a3a32490afd85fec295615ab0bf585dac3a620b310a688b822d29b16b930a682afca29b09c53c5a58536fc9a444d0a9f5f93618021e6d055f822b4a2f263250a8e85e042bf617fb059085484295615ab0bf585e6c2ed615310fc885e4412721fc90532851e2889b484d055f5e136288e1eab2b845a136b01a5b74a426c20043a3a17530e6c827142dc217613c069d234961a6b351e3285c042fe21dd50fc485ccc3e6608b30a598234c39a616d30f6982f4c18660b8b0a258532c1396170b0b5a821542caa159d377a9aa3439525555045585aac29561eab0edd8206c2b7665f50fe45aa363a3a09630fff87d4412420b3d0f9e8550c299a2c7304f65d23639ca1d690bb48982464c21cb3055985acc11a61cd30b6985ccc3f660af30a8585dcc2f161c4b0a798792cd21a1689231a92c363bee0c010bc0822ac2d5614ab0f55857ec130e081b0a23964348a1b1e7f0e968de4ab21b56350e9f5a43610020c011fd88b8fc56ca162105108a0742d6a16552206877dc2f0208ab0b5582c6429561eab0bfc855ac2c36153b0edd857ec103615bb0a2392d54ac6a5b54a206caa847291780dabfa960362ed226090e5985acc11a616d30b998542c2b161f8b056987a2c93e957f5adba830043bee1781045585aac29561eab0ab58586c2a761dbb0afd8206c2b761d8f36508733acbeb0b6d053a8bfa2f3eb1f91291a8c9042a6149f584b187ffc3f621e550bc48c2943a1a2324b77ac20043c921d1d04b18f194d66a17010bf8877543f1217330f99822cc296608d30e6985b4c3da61cb304b982dcc106615b304e585c2c3c720a910b5a859542b3a2aa10e2c8550c4b523fad0a898244c3b4a30190ba456dd610021e490e8e8258c14021fb10f2a821242e661f330459852cc11a61cd30b6987b4c18661cb304b982dcc14961dd3041982fcc3b16080b0b8585ad43c7278750ace9b1d42e9216910ed2855042fca1cdd0e8c874943a261d8cb63ac792412920b51108e851b42f861d8cbc3ac74743a7a3328b43ac5b84d46948758400830043a3a0b1d0ab182714f16a1ec30ee185f3c2c9e3d1d0f5585aac2b361cdb0ec38886c6f2616af0e96821c4e08a1e7f04249acd42e6614b3046987b4c2e96170b1a428510c14866ab50b8087e043caa17810b5a875642baa17d90ace8586410463f7ab55ac30043a3a15c10eea85e042d6a08990b2a85f642b3a15990aac852f439461d6ebc5ad5c843e1e3d1d0f559c2d62d56159b05038cc4c698266e9051c5bcd63f0e219d0a558dc72ae6b09c50e9695c84a2f2356cad9ac2714ae416b358fa982b4c11a616d30b9985acce0a97d3585ef82fd4d8d26ad905f285794673d653584008792417ca34990415828ac3c5608d30b698574c2e660ad30f59821249eaa1f88ab1ac558c3a5a3aeca31ac775449be0a8d0b5a5a8d62ea609c52eea95552a46b73d50f5582cec906a156b0eb5852ac1556095b0e2d87ce43fca08a512a6851e2906b1531056887f24114a1f390a2d8716c2cb61e5b0a5582aac2b560bab04dd877ec2a3617bb36505cf5616d60a5b0a9887ce415a240b8aeeac22ac2d5614ab0f55855ac2c36153b0edd857ec103615bb20ea85f3cd942164ea0ead45e43a5a5b553b6a8fa7c396576d58f249c1543e661cd30ad9953543c3a1fad05b687f243952174905d8878a42e22153105688733aa9ab1e490e76983542e9208290fe4879a417da256d0ec758356395237190fe4859447ba21530a7aac7ec417623308abaad93243f11675585c79b284159d7b55b05487ce2b6ab16cf365085e3a96ab0b1d0ab1859743d861dc30b578593c6ada1cc517348886aaaab1df71ab65955638ee16770fdb82cdc2e6e1f371ab6822ac2d5614ab0f55855ac2c36153b0edd857ec103615bb0a238b004d9416a558515878ac11a616d30ae985ccc15a61eb320545b1562cea0bf50a539ab62a8ab1fe10577591563fc21ef6a22ac24e428f178558f5d82eac173568558ffa85fd42ebd705593048da7aa0ab17e50a898811280ab1563040d82fec578215ad0ed683072af2b4d95164e881b4e92a207cadcac558c149235a90f75857ac2bda14ab0f558304c2fd636bea6cac81b46bda2f4315585965678e22b6137f29b714661969958bc88764464017195846987d4c5fe161958ab196a542b5a1dad334a99f94143a1f15208a59a56392a1715208a83072b52b72950b8a9905457817295a14a82c72a52b09e90f6282922852b7615330a87aac2efa14fd10545d25616da151caa4ac79243a3a1749103f87c4449e608dd04aa5c256388208210b8058256396616b30f598234c2da615d3053985b2c15a61e4b0f159ac52b62b1efd19f25ac5669321743318a87d0aa62b1eab3b0a58c563a3a3b5515ea8852aba2b080d3f0a5b4563cee0b5f047f8759c2a6e170f0eff87c7c2ffe093f0406945e47cbe7814a08adeae417f57e15a8bc9d8543d560abb29d25d856288e5414ab0adb0042f016615a9fc945e458021f870a23852ac3d5614bb05039a9e2842b0bb50a5d82aec29561eab0fc39505658024bb8b20ac5faca80a081abc0ac79dc11fe1d670a9b85c3c3bfe1f1f0bff95794127d5fe5a8bc96792dfcb253504e98c4d45ec157e58550828e2cfcb15630ad6876b4141e0b7f0fbf820fc2c3a080d0afd82fec29561eab04558201ca3c955e584f482034a2f21ec52cf2d701497723c5f0f559479615764678b0f2c5d4c88ca7ae50f138295c29de1e1f058f82adc13d26424bd72c2c74d9ca0a5d0b2e8259c3c6e1e3f0b3b8203413d24f24b672d2394101a15b70bab827dc114e1c9f051f827a4f84948e5858e8558c8eca0bfd04018719c106e0b9d0b71828fc38ee09e92a9251d9618020b1d22b287654172a0b270aab8727c3d6e09e925dc87aac1576081105da5559678e27e650be851596c2ca09e9044b82cdc2b6e0ac723d28af02c2cb63a53c1299992fccb1e4918e082544b58a292515b09e712cccb0c01058e8558cb84a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4f054794bf6e9d278e911e650bf6167e7709307e573f612e214a8b67ec300414922e1b2a7ec528429b164fd8f558566c120e1783057c8eb64107209c5057e583f6c6fa577d1f8185a7ccaf96f7d85f08fb8a9efb6bc116355ddf66f2617feabbec558c104a0c250e7b853bc3c3e0b1f0f8f85ab486f9637d8af7935f286fb0af904e282a547ada5baca6bec5a7ccafa507d0edb595f615f2617ca2bec3004163a1f41171b85b5292fb08a50f9c5c5f616622b2921a6585f63bee08bf0e5f93eb4157d6e7d8afd85fec295615ab0bb593af28cfb16c73d5e827dab4fb17910598855ac3ad614ab0555826ec3a760bbb053a931f6163a0b6d0bc89a1b45fd1447d8e6385ab42acd587d849b85ab43e2d487db56c82f7ae0fb523d0adb541f613de15f7203ec7cfcbf797fbda36c8750abf7b14a727de5bef63e4a2de6a7dec52fcdb7977bd84009acd4a77a17010bf887754119a0b8b3a8e85e2aa77b1fb10f2a85634d60227490ac55b6f6b57a0abea6dec30042ac608ab0bf58746c3f0e46bd0bc087f24182617091530586f616f6177b0a5587aac16d64ebd8e9882cc4ad7b1d910bc891af6477a0c00bd5ec59d4be995abd8456874b43eae64bcb95ec20042a161d0b04698734c3ea61d8b0b8087ec43caa1e8cb25ec2a7cd0ba1ea1057c83004ba7a0a570e7b853bc3c3e0b1f05779b154138a1eef3754830ec2c761e3b0a5587aac2b5608ab04038566c2ed6445d20ae574f611ae169f3f2e988f43ebe653db62a82f7a8a7b08010f24820ac18560a2b0f158234c39a616d30ae985ccc2be614f30f5982e243f620bb10438887942e9216f90be08bb52a47b0bf5356c588f69bba1edf0aef87bdc11be09c5060094f743e0259ed060087c8429a2483dab9093f74295617eb040387f2482ba1791145e53f762ad61f1b0f4d82cc42fb20a390bc8823f416fa230104cc54f76180223292cf695c84903a721d0bc053776641217a10b3087d4c15a608d30b6985ccc2d6626090e9f827143bee08bf336e57b76136208710b57872642e0956dd8aac91372cdbb0c010a9f872fcf1ba59ed2b909c8741662156b05b5852ac3d5608ab04038566c2f021f2120ae5137610ca1444bc6ec30043b2217910fc898d743a62156b0a55822ac2fd617810fe4872a464c20bb105c487bc43fe209c51334967b42eb21d6eb1aec3004eaba1781119482714397e481cbaaec30043e4214d10fe485fac103614ab0f5587a6c140e1cbf20aec271451d57e5d86008558c2b5a1dad050782dfc3efe1cdf0f0e857ec17f617fb0a5587aac2b566c5504e2822ac100e159b0bb5820fc51d6445d8e9882cc43e422128b42ec30042ac6519d2a4e856b43b5a17ad04eb8283c2f3e1cdf0f5f821fc3c3a6535359a91c74be3a15fb0efd8d9e429560aab05fa822ac1776083f057c992742b821dd50bc085ad43b220855057a5467618020a570e7b853bc15de1fef05f798334d66a6535057c992742b8209c53754830ec3c7614ab0ad5822ac2ed617811ab6876441661549d845f96272c93b08010b8087e049999589db4b682be4397e169f3f8e5427629120968b04ec5e6c12b64454bf8ec235cf2395f1d8a8585c2c11a61ed30e59852cce0a9471d913295e02f63b1e5d0fac94102d63b0a990a9185c12e63b0aab0ac354c76401215030afa50c76163a1d9d0bde826642c0a1c62ba8ec234c39a6173305599c152f23b1df7248e994d42a7d491d8faf854fcfa6a1675222683004138a59ed2b909c874f43a2329240e85e02f43b08010ae085c04d66a1d3eb90ec76441662156b0eb582dac29560aab0f55826ec100e0bbb0e838566c14ea68ed198952076163a08ab0e5585aac3b5614ab055587aac1756156b0f4d8276c187609870f358f4742c0e0b310f689bdb4698233130bc8829a414260a39054a82a942c0a706d1180567b618020b1d0e9895c842ad61d6b05b5852ac15561eab0455826ec100e15db05dd8741c2b360a751a608cc4c147268ed0bc0823643cba0a9919c7830f42dea1cf50bc8875b4154a3b02b476c30042f061d911f3887b0415ea16f50eb687c0adedb09630ab1822ac395616ab0a5582aac3d56156b061d879ac16621ed10b88872a42cd20a69170c88834152a1fad06098789454323c0ab4b6c200414021f81369687d7ac2db0af904e291d0469820a070b0387aac17563b810ed58d5b2f4db0be51a4c820ac145608d30b6985ccc14e60ad3329c571b639fa09c50b31531b62d9609cb046985b4c396608b3382a561b6413e6a78b436c5b5417ba1ef4b836c5ef438c5506db65082b44127209690a3c8556429114fadbb0a945e43d56356d04e289d1af75b53ad104e56eb6138a2b46b5d6d9154138a2654b9d6c5e445aa153ad85dd98eb66742151ca1d6c3004163a15630ff090ab47a3a0c130f55875b42d56159b050385e0440da1cd10eac855ac3ad614ab055585e6c12b609bb05dd94ab412721479040a828e47dae2728a956c7e44160626f4a156c599418020b1d0ff08f4743d5616ab050385e0440da1cd10eac855ac3ad614ab055585e6c12b61c5b0a3c879e41272098315b787e443cba1e150e81852641571732d85258792c11a616d30b9985acc56916d2d8400879243a3a09352e668294c3eca0be5329a8d26410560c2b0515858ac3c5608d30e6985b4c3da615d30b998542c2ee6090b0569875cc3d6608490fc4826c42f6215b10f20993242e9209b50b5a872a43d5215f10fea88bb411ae08bd057c8f0042bde30bd25e68759c3bfe0b5f047f85c3c2ffe1e4f3d9487f3a979b1cbf326685a7c180265cd04c08719c2b8e0bc70fe3942e4184d65cda4e6876fc2fee0b8f2b9a85afa939b0c010f36822b42a3a15fb0efd85fec29560aab0ad5822ac2fd61e1b0bb587f242f2215310598852a42a4208a504bb85e02b99b0af93b8493336117e1ca72466553363b0e7778b266c7afc115a09c523545633678be34c123a05233611ae0b3f0af790332c19b5f4d0f7750336de9a0bdf2fa6c2fd4b0716f4d8b3a85a7c397e) (ReplayFast.packedGroup 6 0x5794b919c30042ac6256d15ce82294bfa61fc904298260c15a226ab0498825a42b220b090bc0520ce2d5a08ad0e96829dc2cfe77bd05df57f4e16d6081b0b1d9d8043f920ad105328b3bc12615bd385068f472d7a70a4f25e9d3f84141a514ca9e9c7cfc8ba563d3857c9d74a87a71d650fa2875142b7225a90f2c5d74e2d5a0be12b699ae628ba77d531a645e74e3ffe281aace9c3004163a0a990e4c95852a3a71eab0ead5874e3fe6080b046985b4c3ea61cb30459902a2ada70c0112b38b3fc7c0e2b8f052487f24141208690bc087644ae517cd38b559734e2b360a0735a95334e163a15630b318798c11263b1f06099c34ca97148d38ba087c12e1a70b1d0ece820f429b21fd8bfa9d0de415295f5384ec874e428f14f5386008734410f23b4d0bc051d4e16d6081b0a2390282d6a70a393374858e2e6a716ab1e5a87aac3e922d4cbea9c57a4caa61df505068529c90f95553b6749bb62caa75653329e5154e2d56159b05038a3ac743e3312b8a9c2194723151538400830042c320899040285e0438e215c10b805594e2cea55a30f228235ce7255a538b569e0a2d4a772d90b1c5294e163a1e5d04038301c29560aab046d85b6c88a61c45054a87c9456b144538ab187f9438ca37a6b429c558c3eb20ba305be8291415b614ab0f4d8261c3fb21c630f118581440d14793858e8736c3db60a07358e9ec72e72715ef045f872fca3254393840083004f32617810ae085d642e020a450fd892102f32708010fc097b742e0217f1171f5464eee120b3f06009ea4c151266930ac082be417c25d98b349c2be417c227e2bd49c76dc3a8a1745057c9124ae5270b1d0ab18218c2b460ba31b448304c2a061e5cba49c30043a420b210b225124ebe2668930b4f985f2d1270c0104c0856042a221d110eb39a68c2a615f138e5382afc3a5e08ad0e9685a7c3bee59133e719944c2dc2356d2d71822ac39560b6d0a5582aac2bf616fb192787872ca275721390e969f4b5c55913b3099b84c6ada08ab0b55852ac3d560c3b040d8eea2dc275721390e969f4bec61fc8b309c7d24c42659ed2b90821a4e43a4de314e49e38ac42715630b708d5b411561cab0b55852ac15561eab0ab58586c3d360c3b0a9d876ec2bf609870b6d87c1c3a8e1447054a87c94164a5e6328718304c2a620bed0568821bc163a17830ad18714c2c8a1dbd0ec15378eb5c65f632e7187f2438d208692cf68d5b4115616ab0a5587aac2ad6161b0f4d830ec2a761dbb0afd8261c441a5e63054a56b8e18021fe53e718eb542ec259ed0f90920f2f9c7146504375738ebec61fc93c71852ac18760a950f929438af1c708ab0e8d87e1c8d7a356d10745438e2ad61f1b0f4d8261ca6c55f638bf58206c29561eab0f8d87a6c187609870b558281c152a356d28b154d8e18023a310ab1872ac2d561dab055587aac17560b1b0a238581c18260bed04b4820c4a2c74fdd19898d304863a2300af31c30042ac652630bc0872ac2d560aab0f5582bac288e088921318304aa4c70c010b908c2c284c70c010bc1871a410d21d310e9085e04395616ab0ed582aac3d560bab057582c6c2ab61f070ea38206c3f3615bb0b0385224a0da34c10ad18718c38a616050ec187d643fb163a385228211410c614630ff287f64e5b21d04aad1c529c394e08d72b515e68e170a0a94acd1c5714389169a38ab582dac2ed614ab0f55856ac100e1f870ec385fec507976a384e28b01aad4742fd04bc855e42bca0b650a7285a7c18020b1d2e9187fa410320c190a4b853dc39ee0a0f0487852042f3a085d0abb825dc3f227d230f5082f84166e170f0ba99e7d4a46a0ad10bf5852ac3ed6145b0f9c925f4164a08f124e69a1d42fed7d23b27e8f472ba470b1d0ab182cfca4460bfd0bfe87ff41006081305ce8773c67a21c4f345487aac2d560b3b1ab682cc43ad60aab0e2d82eec29721ef50b7a822643cda16d4a911c558cb0866ac33011820942c4a0a8f1ab687e44115614ab0a2d830ec3e720bd9375485d4c3e3d60239ab682f842ec216e10455872ac2d5665550a5582aac3d56156b0b0d854ec3b7615fb057582c6c2ab61f07040d87e6c2b76144723618b00493861e4f365087f3a938709c53a64958d4ceaa0a75263e87f24ad860a651469941b2ad8709970ea7907528d8717cf0b278c86cd9416ac3858e8558ca18677430f618270c146e151f0be78f4743d561d870bff85d4c138a0a631409822b490ea17bea861c30042ac608250612858942bc6630305a75dd0ec37a6f35373e8b004a29a4b432c8187c3a96870b1d0ab187e441662717d0ab5875ac16d6176b0a5582aac3d5615ab0bf58746c2f36095b04dd8201c2f5608eb0f0d8716c2bb60bbb0acd878ec14ea5bfd2601875b416da1e6d1c1f854e418261fc90f3299c0c113226f13c74852e43cba1e15047a8d022b0871ea138c182c742ac6175334c187b0c13861dc30bf1828dc2f9e164f14098c8247a3a09c50fa987aac11a61cdb0f6d8761c2e66221b2b6e8298c8a1a16af0eb7822b43fe23f1f0bdf5a60ea29a5b3505475c60e397e0b1d0ab1997f48e061f0f05a787e44c37a6f35373e9c5f41662156b0eb582dac29560aab0f5585fac2f3609bb04038786c38b60bbb0acd854e414ea5bfd0eb682db43cda383f060987f243cca67033c74822644de21e15145459c0e8d7a47fca381c30042ac659030412830942c4a15e33181c2a3c3f220b310ab5875ac29560aab04558256c2e0e1c5b297e5640e6c7a61bd10ce8f4743d5616ab0fd5853ac2b360a07103695e542ad61d6b0a5582aac2fd61d1b0bcd8256c13761e1b0e2d82eec14ea1d8f2601c558c3f225bfd0eb682db43cda383f060987f242cca0ad104b491ff446e208990f0a85124398a0ab90e788add28ffb4dbd12fa826b2b7fb0c010ab182bd43c3a1ef505818304c17da1fc90452852a42d82178d2d3e597f62c2a1d150aa99c7f43f2261fd05985c7f63e1e0a8f1dae587f6180215630ab5875ac29560aab04558256c2e0e1f870e2d8b0042c4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b04159bfac69323e612d0587d7abfd709ef2cf55bfae13961dcb0b698574c11661d3322f55efae130e0b870a55856ac100e1d9b35a958fae3fe6080b06058234c2da61ed30fa9822cc2a6645eb8fc49bdac109159eba0058234c3ea61cb304158d264d0160bdebf75c73bca87216eeb775c27bc3ebe7cd905ef55baed8f22b6eb375c2c742ac62a0f0bc98c3ac2fda0a930ed182b3416ea1e5d0e268201c29560a7aba75c558c3cda162319bd8587461d6447906098214c3fca5140b075d69cc13de7b6abfb5c281c3b0e2edeb7b5c20043fa217d10a20890a2ced70c0105a09234af6d71f5735b556dae3fea5cd8b5b5db32c2dca1ee504f291eac3ece0a770a3b87adcbcd60abebab5d15ac3d5616ab23a5515ae2c760bfb1428945ac1239496b8a7c939cccae5516b8ab197ce4686214531c66579aed29609b70ffa9c1f4556a3c5f31929d8543e6e1eab0ec39852ceef234c10fbc87a84176e1e630b3197744593616510a41981ac116e09450a5b821942ab21e78b035c2c742a461e5d0bde87a8c3cf223990ff282db448d947ab8e8e8258c3a8a174536e59aaac1586095f05ff855bc155e46732f4582efcf55609df34d587aac140e452ab4d5c206c17f6144714289d854123a56350fd6858fc39da167f2319851545c9272bcbd55d402cb55714f905275aaae18020b1d2a5587654172a1c5f05f382d7c9856149f2cb99bc92a95777cb3995857fc16de4c2b0eef95cac3d56163b14289d854e31665730fe78d0c410ca38ccab95c5aac15760a07363c919e4b572718b32b95ccaeda5614af3da597a2c2dbe1ff516135b4ae985646733115824bcf25617aea295c761cbd95792ba0958d304fb96081b0b1d87bec17f65a2aa095c201c180e0a070a5582aac3d560c3b0afd85bec10365a2b8a2382474ac6a324525998263ac4576c792805900143d56617332b9530ae10021e490ffa93cc46ee25d21131f8fc143fa209491f60830a47a161fc10b80823444cae14d2bbe5c245c2e2e1ee70b73919ccfd1617e7362a87f9c78be76151a609f72e3d561d8737655b72e3d420989040b8bfc410c209a104b087d4c29a608d30e6985b2c2f162aa933659512abd9734c13765c798c2cc615230f118ad62cd971d1d04b18730c1586095f05ff8277c39fa23d52bfc821d462de167eb665c52fc3a3a09632ca587bf413fa1c5f048b851dc16f208e921a59fd2cce9616debfa5c7fd43a8609cb1b4685b4c66923e8cb3a5ded2c2bfd474bb63c96ae2f6974673280588f54d8f21f79192f92dcc2b9d434b8f508bfc412c21f530b6f8234ce52a16cb061f85fd43a85594ba925876dad29723e5363c9852ae2970a413b045452e47524b38b0a5d19cccc961eab200289d1c136e1f791bb887cdacc97761520c5856dcd21209b72805853e42e6d524bb2c587a84e7160b7904b08bfc410c209a12a25dc12cfae60abb0f559d854831652510e4f5c12ef716467337c587aac800a324513a35be2eec2a418b1f64949447efe500b0baf5ee2e3bbe7295049f885bca4a1738b85f385c5c8ce62a65280589d1c2fce1eab362a9d8543fcd658b967d9862c157d798b8f2485d243e2208d10ae85c62e42de4173049f5862ecd160816a0c5dd85477317e8b95329402abd1736df0e9187aac140e1d8714e059a2e11d2528aa345c20043c920a210b80871049bb215d0a945d93cc2d3e4c8b1bb89722e8ce6500b0faf5322e8ce6500b14529542ac91708712d85820043a3a09630aa193c2c710209850e7182cf42cb209933a7953c2e3c9209630ab2826942b4a54f30ba456c2e10021d1d04b187e0ce5e615650ad28201439c614dd19f9825041631550ba0058234c3ea61cb304158d264d0165a0b0baf9282c78be761530e98d3043d561d870f319dde417865df3046f5682e6f66263f2ee45282e163a092f0baf8f17cec2a34c10f558761c2cc61e630a91879742f7a67b30f8c8263ad0170963259c90c8453b1500bb63c92c84b571400b8400879242c6617330fe885f4410921f890614851043f821ea9193052fce2e6608b3046985b4c39660933259c577ce3c9209630438821242e661f3304598234c39a616d30619872cc1066160b0ec58212c126609cb0fe885f443e86549504a4876a4a0aa1e90b579c548c95e71e233e605cbce3c9209630bf28e204124a1ce30ba482bb4bb0174f38f1085332a9e7209b0e71593cebee665731bb889d64a1e65179363c8c912a1e714f923399b1e4d0aa4e72afb9d95cc6ee273730a7c939cc2fea68550e4f88f5464be4b738f55985cae6e776150f5582aeca2e67d73860082c743b2a0b9505da8527aaae71f790fa7595ce29f21f790f875e5ced4aa082aacb9c73f429760abb17ca85aeaa2e7325f1922585ceec2a5e72a0b9cad8478e25d38af39c53e477324e7397b08ad8478e24b390ac7519ce3b562a551972569ce18020b1d0ff482064292e14f70f078543c290216810a7382de4ff6648730b87899543ef237710abb521ce2e1e3ad9132a8566ca62a467cbfd9dbecc8f66170eb7d9c7bdc1822467d298a851aacf6730550fec51ece39fa3055210256ece13a279330efb83004163a55b30eca82e54fc82149f057c87f846fd155b3ab9982c543ebe160d34d9566ce80021d1cb4d9c7f8418020b1d18e587aac2d56159b055d8281cc96676b38a3a821d4b5661ec1061e9f1e2b5670c012159820e415421780a959c2004108221e4a159c2c74c9661475043a820e43eaa1fbd0f2e592ce56f60b1ca259c247412da21e8ac59c7fc48a7968b38b658272c11a616d30525859cc65497f338ed1963e2be6708cf0baf823e4d4657733ac9c87d7aae6755330faf59cce2d561eab2f9c8d0c42cca32cca599d872468617333846985b4c3ea60a4b0b39974ce5e3e32a4b699cdb7c3d5616ab16df554ce2c1a6533857c87f848d717933849a852fca7a5693385069d852926708ab0b55876ac29561eab05d58261c288e16071a60958ce3cc63b1f0b31518ce17ea7ff0bd19c7e24f3b21684b519c2834a2f2) (ReplayFast.packedGroup 6 0x70db05ef9371cea724a51329985c5c8ce67e8aa6e3c2de42fea52512ce39f2ece38e756aace3c2714602609373b635c71e3eae56c722ad9c91a838f1d2305525fb1e3d566dc8af63c2714118a0b6ea763d611c12c576c797f89c91aad8f7f870edb59b1e3c9209630ab287694174a1749325c8738aa58f6f810b1c58b1e2b360a071fe6992ccdf016cc7bfa385922998f253528a55d31e1002269f0e8e5931e3e2a2c010fc38511c148e14ab0f5582eacf5b160c7bb849dd1a818f79330faf5fd1e48826cfcafa3c226429323b8ea7a3c72f42b057747add990b6c297e7fdb0b4f877dcfa8d6b478e2887ce2968f1ef730f29b452a68f1c9f04088203484297d47b0fd87cfc59f67d870fab9be1ce28e61470bf387b14101a08113bc35c51e39de081125c35851ee48e695aa0a3c20043ea60c330e599291a9c8f08010f2487f447d821c410ba482014589a1cb2a523de62c2e017247a9289911c17ca34990415878ac11a615d30b1987acc9671644784b19546c475258478e5987acc57fe08d30ae985b2c3c562b12bfc3c7b1410226b86b7c3c7a843d8a5786bbc3ca994d70d5787b4ad859d4f9766b86bdc3c21cc2de63b0cb5c3da0a4157d4b878e7787b14391e14f930e282afafb0f093522c38205adb0f1ee50aa29bbeaeb0f09e505f2945ec8bf5458784009a21c3d421da10e3087d5c2e021f530a6982b4c11a61cd30b69858cc3fe60a330bc58712c159616b3051587b1413de3ec911d48c3cc69320abf3afd881fc399e1d8f0e5487de48b425460b443deaf43eae09ef0e8e8258c6ee245fb374d974849e626f7b11d49fbeccaf61fd104698742c161621730b88830cc1716144b05258732c39a616d304198762c1096080b04e587b143e860c0313df937ec439a08ab0e5585aac3b5614ab055587aac17560c3b0a9d876ec3ef615fb04c387a1c103615bb0a238581c157e49333a648d3048afa1e630b3182f0ccd8267fb0a6785f7c2b1e66c9051e87a0c2b3a1d63046e88bcacff726d90e678763c10de153f0e9f87fb416da68010fe485a4c39522b0d0468537ee157e75fb8e6787de489625630a2fdc2f946932082b05158234c2da60ad33f7d587eed07660fb3e3d5fbee2c66150b32bd5bbee10021d1d2ab293cc4ba42657b0a858742c16161f0b10b98234c39a616d30ae9851cc1496087304e5879cc3e8670fb0b8e8537415b2082104ac5c3ee3a3a33d516f5583ee3d8a797b055f5fdee127e517910e65bdee10021d1d0e5982acc2d661eb304698734c2da615d30a8585b2c12161e4b0f1587ad44b8a17430e9e830843fa9657b84da9bb6c3d69797ba33988732b2f70963311299654dc4a1ce2a8bdc20043c9215493f75873bc2cea7fbb046987d4cadb667bb0b39879cc2da615d3049987c2c3fa20a4104da5f1ee3d8a6cbb2edd8287c88f6167521dd9fbaa88f716ef1e2f9d8543d5615eb0a4d8566c3b0e7dbb0b245feee3fa6163305398542c3fa22a6b0f4859eee100256db0b80859cc3ce616d30ae9824cc3e162df4a1ddd4484157d7dbbbadd85c7abb775cbb34dd5b6ee703e1fe512365d6ee69821e630b3198f6ca50a1523395d5a6ee163a0abf1a6f98aec2ebe3c5f3b0a8d3043d5630552942857ac29361d870ece859242cc663db395dc7a8c5bfe6678b15dc59d4648a6828be5dc53e43b1d5cbba25d9acead97708ab10ba89b2429561c691ceb512ee3a3a09630f7e827f417ae09170ea185b2c13961dcb1b468234c2da615d30e30872cc16161d331205826d2d6771f57369d52cee54e21561304a88ea4e4a2622537128d262da770b1d055f958ecd8aa1fe71e2f9d85469821eab182a94a142bd6149b0ec38839c2c9263db0b31824146d61563bb4848a9c4d47668290fbc8533ad4773c5f3b0a87aac2bd6149b0acd8761c2c9263db333c85fac143614ab05d5857ec148e283cb41dc25e47ee21ec522b599ccc3d5677dabfedc77d483161eab0b5599f6aefb721cd2bedc9d1c157d67db840b87fd4d7b57bdb8bd282bb43f516bdb8f6285a7c3bee59daa9edc514493b563db860082c74990214f91a6094a142cc61d9d0bde830e415820998acedd876c7cbe1f5ea4edc2db4114a14a8a8edc75b4a63961db8faf97f9477317edb851585b4c9b816edb840087f44e29617d0ab6dc20043db216d9396d824cc2da60b0b30e05cb6e10021fd1384a85f4285b74a51286d5f36e138a0bfeae6dc258c7c9664daa66dc258c710272f3326dc528c39c544db8ff99c654c7d558dba9fc8203478be209eb86dc2034e52950dbb075877d4acb61f5739ad827bc297e755abbadc7de44e8e33473df587aacb8da1f9b0a239256ae6b71d1d04b187bf413fa09170a3b82de4ff7a2ff0baadc205c16f21db722adcbfc412c2525134adc8bec3ebd495b8aac82194573a15a305d1824e4e8824900b72dc2e242ff20bc129595596e59f6665b8fab9896c297e739aad2dc200414421e58a52dc5d149af26ab920545896e3a3a09630f7e827f43bfa14e30f078717c293a09170a3b8750c11d216cb0ee58234c2ba61f530e59851cc16e61d3337f592ce413ca1d450ba290f4cae36240b12645ce6e93361f6f05f387adc11d2559b04f29366e69323d0920055566eaa361c9f04069106c293e174526155266e84361ee504f2876dc3a8a174504f796a6add371f5304e98234c2ba6150b0b658552c6bf55a9bb78d8205ad5374c9b2dd68519438ca1fc912df85fb4dc8217a32e365326e163a15630bc187f943e4a1725223c8304c3fda28650ad18714c170e1d830ede8a61ade374c2b268d53c6e3dee080d04fb55c6ea636080d049f87ebc2a5e3f7f0a67942e42b1d531b849785ebc3bbe08cf04c78c914a1714d1b8efb9f86c3ebd551b84b194944a43608d30b1985b2c96721f430f598affc3c062908bf0dc203445f6086f055f949449266496b363c9486c11a61633259c8ad844015521b8e59820acd015421bb60d8205af8377f3319e55706e3ef27beab60dc76dc11d25feb0406827bc8837400b046987d4c3966))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b870e69857cc3d9609850fb28ef12c01f60c73a3b8f15affef14bf37fb57fde2d7a17ccb7fbd20dc167e57f6bbfbc7de4e16957f7addb82afc2ea645f7306387de4d4a22567167f829242c92153f12559b7de185a1d3ea6fbc594c3ca609e505f2965ea8bef147d04be859f438fa22792bdb8292c2c961e4b0aa58234c39a616d30ae987f4c2c661fb305798562c3f1616cb056585acc145609d311d48d2645f421fd10be88594412c615630fbc9c2d4d4a23347167f8959c79161eab0524859244c367beb0a7d87bec17f6144704d88798c17865977043796a143a5e0945060989bac2d2635570f418738c3f020b430a898ec32b2ef0c01172b85f7c5c565b270bc0820a44dd61e910509881129cef1fff0a7f82bfc2bae2b7904e75e9dec8ee1fff213b9b1dc29fe0aff15388273a84ef1d7f0bbf8a9c43d9d6c77b0638fd5ce8ef57b7156b8d302c8ef1f3f383b8274c2ba6154b0a5f889e2e0ef14bf0e67889e414961e4b046985b4c2c6616b31e5055ede7bae2ad7250097b02f76f3ca10f8756ede294e15ef34db52ede44f20a4b0f258552cb75a437d046985b4c2ba61f790af3858cc2d6609d31e5082d3ad36f08bf285b9931c157e15c53b9c96adafd6f1d1d2d8a8258add6f1eeb05f5852ac175608070fc385e1c9d815ab7ba6496764b6721eab0b1d853ec288e44b7117799f5cbe520af92a5bd6764986e5b38a25bc7bac17d614ab05d58201c2f0e5710a85bd84dcfe6e43d716005fcde3d8a573710e682f84986e16aaab9bc79b4439a08ab0b55852ac3d5615fb0b0e877b42bda1563040d8246c288e4bb90fe48304c12e255a70bba88734115614ab0f75829ec497d6137b71b82c3c2ea615c5245c5b8de3d8a56372d1b85c7aac6f7a37351b968dc17fd7a378aff968de2ea648b8b51bd88dc2ea6155305a996f5ac46f67d705f0922e4a86d5c37840d82feceb4d4c378f559d0de2f0668c8aa1bc24fc126e48370b8b5e0de163a09231b1b87932906f5f27113c8292c3c96154b046985b4c2ba616330b598274cf7ad67d78b3a879b4fbad7bd797d09452ab7af4bd70af79931a97af1f1f29eb5cf5efaa615e6a9ebc558c182643d799df8511afbaf0b1d0ab19c79c28fa6ad7052e8597417c6096704f185ffc6026379304c38761c2f0e14ab0f5582eac11560afb05fd82fac439a161d17ff82922d5af1ca7045f85a7cb1ae64d72e6b99f9439bd5cd7bf7382bbc3d8a7f970eef5535ee392161cb26bc7bdc9e3608113ffc5635e18020b1d18099395c3bd21fe9040c85b1c292e14f70e7b85bdc141e1e0f0a8785c3c44f20a4b0f258552c11a616d30ae9858cc2d6609d32cab87f6415f21f790a738f2842aed59578f4d8566c3b3614ab0f55856ac3f0e0bfb05c3937e42c394e57b3f39465c141a64570b13823dc11de161f0e8f889e414961e4b0aa58234c2da615d30b1985acc13a67496b22bdfe5c2ace1d5f049b85c7c161e0bff0aff9e414eb2e1716bfcbd676491725b390f5582fec288e161d26fc8261c2b0e17870a5582aac1756147b0b3d82fac2e1a54672a0b94a52eb2f0a4b0f258552c11a616d30ae9858cc2d6609d3238b5465e2a3a15fb0efd82fec29560aab0f55822ac2fd6147b040387e1c1136167b0af58566c3b0e170d264b9dda4fef647113a335325ef3ce1f1eba4bc558c141a77170ee282094184a14570f648578c2bce1f1f192b8f284439a0b4f0fbc96eb2ee2f081704f787d5c8e2f2fa11e509445c157e0b1d28fc87674ca2e1eab0b558761c7f2216630b1187a8cc8cd651785fd8511c2c3a4df904c3852ac115621cca88bd205c3d56081b048d87e6c3ab60bfb04438511c2c3a441726fc8261c2b0e17870a5582aac1756147b0b3d82fac2e1a546705249505e2c92097124535105e3c9e1fcf0a7c9369ce39148178af58761ceed217eb050d852ac175615fb0523858749bf20abeb3f3c558c3b5a0bad047f858742bf61dfb05fd852ac15561eab04558201c1136167b0af58566c3b0e79e790e69d19c2c921d2331ed5c79e294e0b3f0e53857bcd5cd7ee78406854742bf60bfb0a5587aac11560807055d8f97cecf16ae7860082c74eece60e726739a39c3b2a0b9529a38527a99cf0b1d0ab187b0c2b8615df29bc82034e34d68e7a5a387b143ebe080d36995839e163a156305fe87ff43dbe080d3dd65dd9e117e15f7054f872fc2d3e1df725b35ad9efaa60b16a5b3de59cbace171705069ee9c15f2434caeb3c5714cace74c910e68a994974d656785069ee9c6cfd7967855f85714c2ce74c910e696aac974d61678e8e8258cd4ce1efd04fe8538c17ae20f93a64887342b9e1f7925d35a99ec4ce74c910e68c2fc974d626784f78a9c4399e1f793a6488734974d7467bc7c8fe42a8cf1d711fc95919e10020c010f248558c1826339b0fc3872a4295617490f75857ec7d82161d0b80871a42b822b410e245ee9e141a6bc11fb385472974f2b8f055f9a944b3b20a4916a787f22bb4f1cef30a385f9a9b4f097129ed5d69e6152161caad3c558c15c6096d375c877b43f921ca52e7e5c69ec75a167aa8d3c51d410ea0a390b1c82a843d821780a753c54a43f9176a78ec385e1c77261eab05d582fec17d62212a553c5d1c2fce3457306358a9e163a08ab0ed58cf2c29560bab0a5d8581c413e1475043a82d54177a1e5ca453c3004115617eb1eef5829e3ef21ecea053c2c742f064f46af93dc91ca4a22fa0a793c7fd4102e657d185e59c9e2f6e0c2d05db5ec9ee24e1d1cad93c206c3f361d5b0b1d853ec17f60887112787f22ba4f0a0d1dae5b49e17e24146a693c20043a3a0b3d045e8216461e62173055a825042e0171278fa98c3cc412a08d3059e8e992bc4f1d1d0539859cc11a616d305258272c5552159cad13c2f3c78c235e0a513c52fc3e7e09ef35e35889ea4a2253539235f09e18020b1d0b55857ac167608bb055d8281cfed621cb0b2482924413e6fc70bc0872843f6a1fdd0f6a5bf1e18020b1d0f8085b043f6a0bbd0f1a5ef1e3db274c70b6c5af1eee12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c6d0f31937e4b86e6eb90b0e879943d461f8d0fda878d4394208a104b4522fe3d5670bf8b5598b1aa17f3399305fc22ac3b5614ab05d590f42de7f08010e8e8788410b20ab5056e85672f67f1d1d04b196a7c153a16fd0f078587c38be1d7f0f8e8527416c61763061f873642bfe175304e29e27c2b7e1e2d225d851f4987e15cf391f8ef143eca09e520058234c3ea61cb319328f2843f623db0b91fc5b2c3b9608d30ae987d4c39661d331e50530fe2d721f793a6f8221410ca15593e6f871fcdfbe17450a5797c7c289e1eab1b64942e2dfbf400b226d931b4d66a08d31de2872cc3ee6168b05c58512c2f96082b05728acf4503a16a30f99822cc39a616d30419821cc2de61d8b042582f2c126617d10fe892b7cb5be46df117982234669215351fb951b7e18462ca90bfc56b7e10021c41058c52b7eef7a2245061182ec47d822ce0be6fc74b42f46762f254f8adb2e9bf1e6f0ea29002c11a61f530e59851cc3ee609f30be59bfac778a1f65057299e7c2df2087120548aec43e6608b30a598594439a616d30f69824cc2e16144f22af9557c130a15f136935557e10020821174a5157e1546154d30af87534396a1c8d19a49ee1ac2bf15633acf9ea7c130e15870ec382e1c178614ab055587aac2b5608ab0e7585fac3a36179b04ad8201c2e0e1f870f23858ec3b366f4f15e09817c14ca16650fe48304c1606231cb02fc3004152a08a52fa987f243fb228d3059094272cf3f08012ecf82a8ce0aa1ff104598b82c797e16d30410824cc6b615d9fbd1982a1417e22e94bacfc200410e240a915d887ccc11661cd30b69824ccf53e0bc30f318718c3a5a08a30e3f889146b3a3ec104108d252f53f53bd3dc356a7e297e791eb54fdc07c15b54a9fbee59d8bae53f174504389002ca77a084915d88234c3e6634350e69824942de61ff8bc4fc22b4b3b2762f15e087aac78be54ccb04fc79742a46676abf8fc2c947fd15f1f85039154c9e3f0c01058e851ac2b361edb0fec85d0415320c110f2e82e8ce925631f850d9676417560bbf052399b04763e167f0ab787514ef79791f84008792456f2741f0fb282b9413ca349933e889a5410560c2b0f1587f4411a61cd30ae987f4c2e660a330f599b07c12920c29046887f04777d6c1f8400954bc3c91741fb8d789efc17be0abf0ba985a7c117e15ef300f5c07e29561e9b0fec5807e3bee7cef0f67947bcec5e1eab05038761c698209c52ad79053c44f20a4b0f258552c11a616d30ae9858cc2e66400b0b598274c94b61d453ddb8253c2a9e49ef859287c64907151ef8f24820b4115a1d2d20a782b3c2d9e22790b3e871f414963479046982524176216330b9996b142fe21d88be77c2cfc8cde082d04569053c28fa227905258552c11a615d30b1985ccc801609d30be89296c3c8a1d450b289b6bc142a15150b748af04779217eb0ff58206c18360a1b0a5582aac3d5615ab05d587dac3d36155b0bad8281c10b60a473337905bc127271530a47505beecde15593949885b43e321fd8bb37c57e467d6082eb337d39e41801466f86009d8bc3d5614eb0bad8736c140e1d871a60827142cc655af20a7889e41496154b04698574c2c66173320058274c3fa24a5b0ea285c44db5e15150b748af042fd60a1b2cec852ac17561dbb0b238291ca15e15f90a47820bc9cf233eab6d7c763c10de50b90e97556be3c5a61af052382eac14362bc13bbc854fae35f169f0efb9babac35f16630f3197b04e58227a4b757c2c742ac6752f04169053c28fa227905258552c11a615d30b1985ccc801609d30be887f4494b61e450ea2859442e2270af0bfe8773c3ef23390b857dccbc9e5d50af858e8558c174615a30f2e9476c18254f2f8e6787de4f9a61eab040d82afc2ea60b3f15e08802ae65f15630b1282d3c3e3e15af0fbc9dfdca3a67152ba97d2944b25d552f8ba487a443d5214411ddf564be157e1753045f89efc4e8e1eab05fd857bcbc5f1563202a9433c8ad5762fa02a9d852ac5f422f2a27851f42cc6098705c3852ac2b5608070ecd9153a845f695b117d822fc12c22b790e6797f3c3dde083f0fbc9dfdc4ace2cff0f558af04bb9e1e2d3a1b85f7abf9f15ef059f87de4efee2567167f87aac5782096b0fcd8756c17f614473a75854fc3c5a5dcfb32d851f4f7d61662bae7c298c130e1d8705c3852ac3d5615ab045585fac100e1f8705fd8766c2d76554f306782254182a09153167853e43ef2158f040687d7ca59f2b790e6758b3e2ac6151d048e856b4117e0bdf0f368e0fcb0da0bef057792edc12c22b790f169053aa19f15ad0a8e5833ece9e4f4f0e67822fcde9f34c13df553d3e56f2695abba7c563c101a098eb3a7dfe3cc69e2b790f6f8737c2ebe0aef15e09d852c69f08bf1a609efac299e0b4f0f678af049771554faa27851f48a9f7cbb0b1c822fcd29f1d8f24a7d7d1c1639714f858e9efacbe8e1f0ea0a7c98fcdd364a5b26155b93e28fa22790e318292c2a963c6504c38561c11a615d30ea2852ac1556173304e9875bc11560adb0a6d90e4aa89f525117f89546a889f0a4b0f258552c11a616d30ae9858cc2d6609d332c75fe3e180217530531873f4130e0b870a55856ac11561d9b0b5d9469a971f1f65057282794693226950515878ac2da615d3056987acccb1f2ff1259c5163e797a0c00bcc7c22ac3b5614ab05d587a6c2c0e5c8eb0c7d7014ead5418f8fe482b8cbd1f09653a205ba3e29d20ae90fe45da3e100e1d9b3347c7ffc14721639296385664583e166f045787a94710230c915205723e163a3ed71e0e858e2e91f1d1d0bae875741009448f858e8558cd63a4af2b447c3004efee28eb1220953f2c11f4b3b374d9b61afe1f1d1d3ffb875fc3e3a5bb70aff85d4cc01e147d04be95edc3ef26a5119a38959cefee2cff0524859244c367beb0f5587bc4136214af0b318798c3f361d5b043d87bec17f6144722b58228c17860c010ab185e0c121a5a8524ad8304c4dd61e6f05c987e4c2f02306b04a282a543f0208690f12879e42b32) (ReplayFast.packedGroup 6 0x5ed10f36a84842c3a1ded0af6917e43f920c130a8182dd43cba46290e268768c2ee21f710e6685e04133208d90fec821f43ef20b82cb90d3df59642f120d390c75142e8afb20c390c2b4412d1fb21857c8d5b4662634c129638b07c105dcb21e19082be46ada33131a609253c2e6e1e2d05c770c87da426eb90ef687f2415f2356d20207b4861802156305718268c2bda161d2e1b855b43cca4dbd0e2987c04163a0af91ab68a3ac698252c737a7876f429b1f1219ab682be4662634c124a78263b424315630f368588c5e99fe21858e891bc161a1f491e2c82f35cd820c350ade87c2438ca1c52cb10c20ac18560a2b04698734c2da60a730e398792c3db216d911529bcfc12b1f221846bb08843ebdd2218b318798c2f46c640d110d156ca2fdc221854f8529de7821dc5050f8247cc17e5ca122bf8201c180e1cb70a5582aac2a760a7b0f9d855ed9f821def0f169831c28fa22790b318798c1496154b04d185e8c11a615d304d7b19042c66173304e98751413ce3209303f73f061802156365e08304cdd72162304b6937e48bf20a63047e82b34389a164d05ba85b0415a9cbc184d1891ad0981f3c18ab1b9d0428fa34c1047e82df4100e0c070b03852ac15560bab0a9d829ec3e76157b0ed5aab053d82954122bfbc70509820c133c029bae4e86e096d053182b348bf20b750e267c7074c821db6d8e0c747412c63f7140e087bf413fa2436c0e0cba343c5a1f67153887cdb3d8309d1050682be46ada793337548ab5d358296c1b180876dbcd830c0104d1857b43b9a0bcd0e50858d3b5835e8f0fe466b062ac617835e606ab062ac617830e8f915fcc18e0a770f1682efde1820a0d057c8d5b5798384c106099e014dd72096d0531877b48bf20acd0fe48220c389a475314eb8a0db098309a30af68298c2c3a5c3705c68f46c3b9a17090b1a7c3062f061d1705bc8258411d25a270fbca7d041346090d3a758298b3e83156306099d0dcf00a6eb90eb68298c3bda66eb0fe479d063a3a09630ab18598c3cc61da304d185e8c1786c64146a082b0c2d861d1f0e8b982fc8afe7805060982de414ee0bbf0f118258411d21e2d394f82abb1a839541305f915fd72821db6caa0c587c2bce6ea905bc87de456f20b4edca0c558c2f06780506098284c3c46090d0b3aa99042cfa1f3f113c8792c2a9616d30ae985acc145609d313048d26464129c0105bc93de410de1d2f0ea29e3134c83630130637190618021563057c9baa4c17e5ca106098d5b4100e1e2304498288c3e2614ab054a8ad6c3e361e9b04b2828e42c724ea1043c8266429820930c620c598c3cc61da304d19e0132883e5010aa579106180216ab0af58566c39b60a070ec3b060412f20b790af285b95c302bb810e5882ac42d6208c70e2b87f5c2c6e0b570bb387a5cb346642913a38cfac141a08970e6b87a84172e17570f169ab64e08a2278ddc0ec804b2fe6ac10bf38279c3a2ed5810fb37ce06171a6b38d9c0c558c2f060c130fc3bf604295615070b817f6063f0e08470a5582aac28b6155b0f8382ae4814e1fe50f3c75606163a34c13214965fc4e8e16630f318305c2bce09170f508768c2f461e2d0f2e9831c2a469c01113c7860612ae597f0ef37060610021d1d058e9dffc28fa7f410b318798c3b4617a305e18797412ba083d0a91a8a043d2a159504ab823bc113e1e9f0ed7858bc128a597f22bf8779c2d6e096104749ec0345031d1d04b1be204158616c304718299c2c6e1d1f04ef82efc155e597f22bf8745c14ee09610474878b4e53df8818f248258d260214e30fd387f5c2c3e0b630b6f856fc3cde14af04a2965fc8afe09170a3b8258411d21e2d04388212480161f3304598234c39a616d30fa9872cc2d1608330b058762c1096093325f987434131a1fd1117994ef42c522a0ac980c30058a021cb105588231c38ae0b570e6b87e5c172e59a3113c82514112e154b0f16821c5ca0315d33dc09ccb38a031e4904b1a400444f20a4b0f258252c2a9608d30b6987b4c2ba61fd30b1985ccc15e6158b0b598262c13a61d0d630087714178a1fc50ef7826bc185e457f04a2872dc10e21ff8e300e28043d4208b5059aba804641272fef500c5f1c154e7481397f62807a40233e15900d65fc2e8dd201d1009cbfc439a1db6d100c9824b2fe9c0115bcbd004efee1ccece00c7b9c2dce0c170ea2878b4e089f4018400830043c922b791ad89ef5c3fa21ccf0fbc87f64164217810fc085c043d221fc106148f42cdafe3bbec800c5e0c15de5ec10fc3852ac3f76597f37ffca2fcd2b54fff859085e02efff14a72c7f87a84dbfe0aef044f8277c2dbe1cef05ab965fce8ee17e722ad826dadbff49ff04ab85dbc11de165f2cbf9dfdce8ee22390b5b527feddfe4eff0b1b8747cc18e64293a3b99dfaddff1fd73dbf53bfef5fe1c573b51993fc8ab63efebd7fd2bfc12c2597f040b52bfee9fe72ff9a60965fcefee16630ed194a143ece27790f9b5d3fe3b8a74770e5b593fe18021cb10b248225ab1ff08d7307f5a3fefe8278370f2e8768cbfed60ff854f9edfc86fe1d1f04ef9831cc852457f33bfc2efc3c5a0a76bdbfc587c2dbe60c73214915fca6ff15bf0f16851da86ff757f0af7955fcc18d6d7f8f168751428dd757facbf9769aaaff797f0edb915fe439a7476bcbfc78b492fd597f9ab682be4580d497fb214854fae2ff1cf9055c545fe3aae1cef30a3505fe2dbe5bb71e2b85b7adcff1f870523852ac175615fb050d8b8a2f4ff6df70a9f569fe29f21f1905929ed547f99527f840085c043d2208210ae8571fe100e0a070b03852ac3d560bab0ab58206c3b56214cb43fc200411d2361f33a082122c0ff0b790474917aaff7f15e92a9957efeef7e2bc0b7dfc73f4f8366c78bbdfc5fac10360a1b0a5587aac1756098705038291cbd8153bf8ab1873f4138a45a13cc79efac56de2bc12e3687aacb64e09a30a2387d244b7e0c132f6087b347ff64641040357afe1802080706038281c29560aab0f55852ec2bf60987058d87cec288e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8070ecdbf346583e3312de68f3b84152a6fbd0a3293a9b59a315636ba88737c3dbe0b570f7b8527c15de1ddf0bd7824bc8aa617530f558206c3f360a5b0b1d8511c5782153904c782c943e321f39054a8519438ca1fc90609851442a52175f37dea204429b6147d1d5a75d47e4a21f5305698bd8411a616d30a3e85b2c1456e0917a28a65458aa208ff0f5785c3c3e3e0b6f385f87aac10361f9b052d8511c5782153916008793c12c60b250f8c822e59dc20c0305098b0241685c5518ba9872b43bee2cff7148b8e4332a30c01058e87654172a14ef0bcf82d7c175e1e2f0ba9872b43f6a14bb0e5d82aec2d761ebb0a5582aac3d5615ab05d585fac2e0e1f870aa3823ec2c760bfb2f1782e1c17362bc10406971b414724c9b3cd17c94618020b1d17f8b8245e8a2e8510eca82e5416be1e2f0f47872b439fa1f190b1c9e1543f69f451858e8558c17fa08030eff872bc389e1cfd0f8c82c942c7232b5045c7a14618020b1d43c887fa418321cf70a4085c3c3aee09771d6c85d4c395a0b2504cd8566c15561eab0e358716c29b60bfb2f1787ce46532080d0a94871430f2315637148ace442ea6155305a9823fc3e3e0b6f52888304b6723be910e568b3fdc72315630e7e89d1c668e25670f559baa429f61efb05fd8221c288e0b472f1782035b32285910ad6876b42c398591ccc88523cd536088eecc8d58bceb9d9991f8c887f94164a256d0ad1820bbe32315632dd687e4c1826fe91041785e8c28ca5c78ff48daa6c10ddbe918ab1823fc3d5e1f1f05b78793ce17e0b250f8c8beb43d56cee10fcd8296c2c761539054a969fc11721465058185c4c3f92718b0a94851f4d4a61f04f148c72542a2a16e90e74ab24411fe1eaf0f8fb42443c9dac918ab1872b5d1221675167f89d1c3d560a5b0583a6244144a16250f719eba4145d9891859f8af03d123cd11484882034ee9e083f0a97b42465f5a2bc0c848c73f55e21e0918600872c42d62153705cb87a5c39fa1f1935298cfab5e2308bf0600b34450e22cb110507852042d02170f1d6a875db0e230c01058e87654172a179f0bda8c3945781cb11f1888af0411fe083f0e5698a9d67c1e3118bf58206c29561eab0a5d8261c140ead117b7082dbb5a231cad114f7344614ae1cf70a7787bbc3e3e080d0e56bef834a2348bf0a23714463fe6080b046985b4c3ea608b37488cbfc4d0fda9118bc182b44e0021d315888c7e443c19d111840d858ec288e6e8f3fa97044612061f5d10227f846def64f30df08c5f443fa216510b88830043e86174306018520c15721e790ba093ffb4c236ac1285f915fb0c231f870a238711c148e14ab0f55856ac17561eeb0f4d85aac140e0a1b6c087884656c2260904b19a2cd73c21f430ba1883041506d41114608544cbc4e28890bf27504612c61ce33f6d8ef5b48230c010e6882b442f02a0110fe4760463ffea8115390821db50236bc147f0720464f16209ec408c5fd411d2544ed808c5fd4c44dd01185d58581cc965e0118fbc9ad4b40231f6d0bb889f5b00230b6b040d830043a626995169b7bf863a6256bd169b73f86534a1e62c7f0c30043ffe6e8f333c829242c9208af04a28efac2cddfbe18af7a778377c315af0fd187a943fe20985051e8533428b217d4d9f0ed784297616bb0f5d852ac2b560bab040382e1c17362c06cef0f3784112a6194d6f0c73f43e3dcde1faf099f94e529f5e18a4a986536bc30c0148f0851d410ea14ab0baa87a6cafca1780dcf0c7fcce666080accf0c2874392a0c1cd4f0c57ed93c314ab04559b1e3e3c3c1e14f709ca53a3c30811055b6478611560807233c687863fc21766e0f0dc5e4392afee1a02aafb863d5616ab363c67b86112a5a94f770c511c3d56f6e0e770c558c6036f6e18b559b1e4c58dd6e1bc9982f9b2dc3793305b379b862d56356d22c771b863eaebae0c370d6edc3e2dfae18ec39728375c3e4410f55829ac12d60b6b040d85c6c3f361d5b0eed820ec2c76087b0a7d87bec17f60b0704438511c128e0b4779108261c2b0e0b870bc3852ac155615ab05d5822ac39d61c9b0b9d851ec12f608070f038226c2cf61d9b05f5ad18428fa08d70ab1bbd843b8a082506128589df0c1ef61a2bf827bd34c214a74cb0a5d85cac217e6cbb0c28346ada6f4f198994b1c583e494f69b08587566c25c3704b6855b4154a3c5ad9b0c2c35c6c1d3618ef6857b5b581e3618ab187fb57ac20c1304d1bf8837ac30c010ab182b8c2eda1c9312df82a5428d20a692b9485305bf41e5618bc182744dffdc5618b3a9a56b0ac31d1d0ace855f4b1720a4accb0c52fdf4c209d105bc87cfda2c1f1618adfad684e9bdd1618edb8258411d20a9f0bc1889e456f20a4b0aa58234c2ba616330b998274c399e090d0ec797b452d824a5b303fa19863a8a6daefd30c205c6ada694f19896698610021e4904bc82be43ef214f91922bb1842a0209110fd38299c398e17471ad8889e440e21632f630d6aac153e1ce74630c513c66f21f0eda30c558c294ee8610ee282094184a0a577c30c23bc3a3e0aef21bea5503d0c308d74bd0825e42af20b79403085f9c3bce1ce722bfbd285e38180619a608d5b4e29e3312efd0c2c74662628eb04988294429321e5d0ed187ef42f9997a18e8eb8e843d3a09df3063915fc69820a770f1682efda742356d057c8cc4d6743494f052774e86e86e5ed1052778e86153e60c7735087a848afe34c16ad09706d4d42f1217ad08c8243b6df5a197b08733b6b43537f0b6f75686e6b699a17cd0bc704136e85a1d11085f9bf3431cef3a7f8258413cd99a1860082c742ac617833a1b879b54242161d0ef6857b48bf21fc920208304c2a060b750fbc879748c521c4d05c18768c2ee21ccd115e821f3cd43baa15a5069a8615f2356d19899253c391dbaa18e8e8258c13fa1dfd0b6f9fadc8afe34c10b6594dfc11a60b73465082be46ada7beb147594b1c2b9e15990f3787a942b718ca18a27bd286bda27436da50c3004163a15630bc1a5c84bb4e457f1a60bc704e86e) (ReplayFast.packedGroup 6 0x1d450414a0e24105a1e2d12b3826fc429a438137208588c11da1e630549b26c43eeaa411049860e26f266227905258792c2a9608d30b698574c2e6616b304e98bf044c12320929806962612c615630fff82f8595120a950b52821942cca0a650b378304c3f920a130414a1a24105a172d3c99851fc44f2164b0f258734c2da60a3305d9871cc2be6178b059585acc145686f117e061a2618023e075308859241492306b0a948c21b95131fff59448213be51308c11aab6ca27522240b8e944eafc43fcaf089724485ab43a5ab7090b9b92f4c114a356d0bb087f2439569489055582bac29119489a8e4a1c83c913156363d8915adc4e20c1341848d304c7a6160705d5876ac6ada7cc8f844c558c151294095384855656e12e27124998304c6ada4ea15cd8824e4154a1c7904548214c2c39b7098416874b4f266147d640469c263eae15635284b1ec48ad6e2710efa8304d0612147d1a609e4cc2c0e162d05d5aeb843b56356d366460c262ac6ca710452822a4541e09390b0e8598c10a609870b3c852ac146208ab2e0d694261002082d0456874b4f266b6090fd38299c2c020827055387a9c44f21ff105258252c11a61ed30b99873cdec121ea10fc48b8fc2eca08710b7cbb3c3ec134bd304e36d8263a3a09635604a282429861cc30561859fc90661ff10e9a8c824119a36090a69628263e7ef209913cb53c41496154b4a2085da411a615d305d885ccc13a616bf19049248358131e6f0ab7851bc44f2d4f105d8a510328131d450ba2a6fc5efe279330a3ea7fc43a5ac809041782c94291dc8098aacbf9c414721e9b0a55822ac16b64ea15cd89827413f21cd105688a9633fe3c7b17138b29c42e4a08a504477dfc6105a162d22b5877d575c227a50e3785cbc85b215593919ae6c337e3179760b88765b57e31563054a85a9410ca166505328304c3f920a130bb6820a51be2147d3c99820b48ad6161d0efabe5c31be3d2f1041685ab43a5a793358f8b73c43a8a08270f37855bc2f2e1c6f113c880e4136214a905c88523b63e31e4904b1b8bc488fa17b70a5b851dc14ee22790b258792c39a616d3051982ecc38e615f30bc582cac2d660a2b0ba4a1bc639c6349904048528c15da1d930a66877545d2a7c810f7282613a5e3ff711ab6aadc3c5e31f172c3ea984417c23d9714138cd5bb9e30a890fabafdc3d9e322790b258734c38e615f3174a8b82ba9e3082d0456874b4f266227905258792c2a9694412bc08234c2da615d30e3785afc2e6616b304e987ec44c12320915b287e23fee360bf192b6fdc70ee209c725e990b646ada16e10455826ac295615ab0fb58236c3eb615f954b861dc766e25bd332309af4c289ed97155b8c58744ace324f3df5b488366e31ea1216c8d5b42dc208ab04d5852ac2b561f6b046d8261c3eb615f954b88513c149e0b8f0f169e4cc44f221250bc7874b5a441f9719927ae5c62a9ac6e0ecb8c20b4b03262413c996a5c6172214a905788788c4435b1718e8e8513c149e159cf0b8c5ab58f629c70e0b8c5564a172b9b0ff38c55646ada17610455872ac135614ab0555856ac3d360aeb0b6d87d6c3fb29a710fe482b44e2a65f53049c669c63e9217250444a21c394e35b273a6490b64b8364ea120e38798bc4e315630e528724ca9ad82718b558d5b4efedbc718b558d5b48aa59c7186008558cd5820be10f559a94459fe334712b3820ec29f60bfb0b24829245c56b7b10bc089bac1412418ee438c2195e0e1887184fc91ca3e0e316ad4038924cc2cc621cd0ad19d10464fd807184c3852ac115621cd3df567ec61802cbb10aac827e4108a1d21182c6dec61802327f048489d33cf630b251368927bb8f630a0d2c6661ec6140efae0fdd8c598c3cc65ca104518ec7cebb21ff6e5d8c5564be3d8bb18b0a8745416a62c010fc38211c288e5d270a5582aac3d561e9b0a2d8541c2ab616ab2aa9636c613a27d52fad8cbc0c7b9a3fe30fe4656c63f821588f2d8c20043c921f31045896dac16cdb9b1840d87e6c3ab6163b1bd49115393630b1d0bc187b741105b1b1861d858ec29561eab04558201c2b36356d29636fac71d620a956770851943f92176d665863ac62ac617250f9287f2468a2e6b18b069fefc3fc21d310a6882cc43c3a1f2d0a968a13d0022efe10a7a872ac3b5614ab055582eac3d3614bb0f9d8581cc96617b5051c87d643c69ccb18b069fefc3c3a152d1927752c62ac61fff445885d4c3aa609530eeb8583c183e157f0b3782b7dddc20c12c458c7ffd7a621dd70b078307c2afe166f045782b7dedc26c790e7e877843d5608ab0ed5829ac10361f9b052d858ec29560bab0a9c87a6c11b61607140d87ffd2662084f058e87c6411721d0319c987f6326631fff042787c643e72bcd10494871437a63d53105cb875dc3e5e0a2f0417824bc395ab531a4999b1e3aa6315636b1885ddc3f2e0a6f0ad785ebc395a6c790e7e8738411561cab0b55876ac679614ab055587aac17561e9b061d8261c1536081b0a238581c3cc62bc126698788c6fae0a94eb18c558d28621cdf05ab87bdc15de098f0592927bc3e321eab040d87e6c14b6163b0a238af042a721f39054a85c4428ca1c650fe887f241826163304148284c11a61cb304b99a2e46a3d9431860082c742ac61cad501887fa410321cf70507873f43fb21e9b0ecd852ac2b561f8705c3b3f842cc5a031be3287aac14d61f9b052d82fec39fa1de10e70bcf439fa30c01058e8558c104a0a25052b87bbc2f0291e10ed58cf2c29560bab05d18236c2c0e59d31cd287413e7a30c01058e8558d2ba208250b128295c39920a8f0bc087c643b5633cb045c87ce417560ba30e288581c677995d18ab1854e593a215ad0ed682b243f1e0c1d059287c64101a6b46e4e8c3004926617810e5885ac411921e97059287c6467d608b90f9c8536c38a20aab05818740c2b0e2b590b316db4618021fff04c085444162217a70f938759c184e1fc70ba9872b4f8ca1eab052d9fc7c2b8db2d1d6688d323a5a3098705c3852ac2b56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfbc90f9b65066c18e1db7520cc58b43a7dc419a693a588308331df527937e0661512b068dc0cc558cae2216233f9c97afb50331cd972347206610221d36c40cda56cead5f0198ff382034ead5d019ba9c9d5ab20337fbf0e8b78066ea72618ed00cdfae515d1c019dfb4872fc3bee169f47f477fa76022292505258792defd2154ac7f4f1fa4157df7e9846985b4c2ba616330b598274c998dc7e9c574857dc571ee9e941f4b77a42a9a3dd7637096e54703e1e090ff287f2476f617eb0ae689fab07d31df536dd9a15455dddde98600b15a4efee2cff193f8959c668e6a5164b487aac14920a090a7d82fec6862178162b08b8ab33d31d795e147a7a610021d1d0f4a826542b2a1de7218082de54c2281e933eb952db03d31e9f1c2b8567d95d277f7167f9a9443d561fc90b24829243df60bfb0e34826c43de25a850b0e8fbac3f5a08a30f468ee9c1199cae9f0b496c9b15d36f39147faa3a5c5d21f491ac778ba711d2303f4a74859241492a4e9050487f2410360a1b0f5582eac140e7f6b05239cb0329d31eeb64089badb49d30c010eb885e04115669390a5587bac60de0a48d474cab5c413e57b6c474d6c9c3d5616ab0af58281cf84e164905248827cef7e24aadfb4c57dc397e8f690b4a85bdcd46643b8c7b4c77dd0ad2c76905af9fae4be661cd9623471da618020b1d0ab1b95a4172a1f950f408727c141a2cdd25dc8897467d276a711398f5a4e75a32d156348304c3d560b310e9885bac3af61f91056898b247bba2ae90e44795a6fd725f3362b4c73658c5185698b3aba5a3f2d31efb6888b65a62cca324f12df7a5a62d3e6b86d4b4c2e4c2cc5c969860087f2542d2081b0b4087a05c2d31eab3bfb685a63f9217eb0ff5852ac15561eeb057587224a529ae699a7d9c5fc3d561c5b0acd82aac2fb21d6b051d824c410f20a94fd34c7acc9d8e15d30f158d263d4d308010f24a51043f1215f105f896323a4d362c97e3485474389a15fb0b118e263f8d3156304b6855b4dcfe0c12f634c54a411e1ac698ab18897467d22ad0fa34c20b4115a1d2d7904651a616f24836f234d294588d1a469ab5c825d388d3d069055f611a65802784d45d86e1a6f26622790aa591e04e089a86985988b5342e52f5b0f834e56c411a1b0698a5696edba0d3c6290ab487254142a15151a64857a413d22bc10b74873a4779217eb0ff58206c143659d90a5582aac3d560bab0fb58516c130e155b0b6d85aac2eb60a073bfb8291c69821ea13337a7ec42bf2dda9040b82de43fea95a8eed4c20043c921f31045882f5c186e0b670f8ba8925c05195a9f454820b43a5a081d65548731c3ece1477053b85edc296e0bb7241ba74a42cfa1c7d113c8292c2c961e4b04698734c2da61633057987fcc119616cb0519871cc2be60acb0b59828ac2fa21fd11a4c9557c2e22173772648cfad599208b6e554fd2a5cc527b3f5e54920dc3cde1c7f0ff8875143f12396525f96f2a63a3a09630a618730c1586156f0ea2920cbe95309170e8b85d1c182e0a170f7387fc43a8a1f89329aa9f2444f2263ef454c8f04ef7e166305e18228c891ed3294594a38a5ee5209170e8b85d1c182e0a170b73a700498da5f1d3cb989713ee531d1d04b1b98a526520a9d0f8e852742ec615bf0e3f912ede2c26b35343f92fcc187d8b298e6387d9c28ee9328e994d86bcce4d9329ef14829dc2f6e14b7045b82edc128a8d294e94d17ecba42308d5f0885cdb1a531e490e3e889e41496164b0f258234c39a616d30b1987fcc2d960a330e39857cc159616b3051585f443fa234992aaf85c442e6ee4c90bf28c9cc1309de298e8e8258d1c52b629056198c7b1c531d450ba2820bb6c534d9b20058c114829de629853388d5c4309c629fea48d3242ea614a70f9fb08a334530be511d48ed647789ca298416b88a41512162d5ad0a08a438fde2298a3ba984482fdc2298a5faf0a3045364295d70a3f23785308010f24a5f243e6208b10a588780416ce0b790ffaa00a5c0521f172c3e9831c28fa22794038b21c42c9616630bcb8734c11461c730af98ba545515e02985448f42c508ae5b0c014c20b5ef921e2d0b168535c15aeafc9e370990a51f931eab22b57df263e2e86e1530889e5b2f932cfb43e479f263beabae0d3e4e510417625780c3e4c205df7931ff5241bbe325e792082d0edb96edd4c227a7ef9e4ff7245f4209d30ae98552c44f260c741e4c5ab43b6dfdc9c6e482f94475216b30b698792c44f2fe10c6e4c558c3ffe1db70b5696edcfe1e6ac13063a98443d56147d113c8206c2e36163b05fd8511d00e20a4b0b258598c3cc608d30e698228c17861fd30b198562c3f160a330bc58712c2fa21fd10b28b4b24152a089315078304c3f9216930bc9872a412d21d3f04f6823443de21dd50a6674b262ac6166505328304c3f920a130f11820a4c10a1e91102285f7b599309451c4085f94b9b609033e2282fe41509e4c98f24876a42b4a6cc104687e32612c208e95fa4aa3248bf6414ed464c89e414961e4b0aa58234c2da615d30b999002c2d6609d36c24a19837e93082d0f16858b506921eab0f7d82fec288e456b63a4aeb8414ca286f13d271d2610361f9b0ead858ec3df60bfb0443915ac152abae1713887f7c4f4a1e6d0b0e911e4c392178ec1a4d25fc3a7dfd498fff8274504e21eab05b58206c1236171b0fcd8756c3bb6083b0b1d821ec3df60bfb05838221c288e094721bcb4a2429fe0aff05d38575d4b120877612487a846ada08ab0ed5852ac175609870b038d30544927933113c8292c3c96154b046985b4c2ba617330b598274c4c12d84904579e74c152a08650532859bc3f921d450414a0e234493082d30d7709263ffeaf896824820b4f266227905258792c2a9608d30b698574c2e6616b304e989824641298490b92822bdb09317452054661263ffe1fc916a682b441262084f0bc1ac443a0931fff0bc18959c429a9f890fe482b441262b111042767e263ffe08a504276be262ac61fff054a821942cca0a650b378304c3f92) (ReplayFast.packedGroup 6 0xf2794f3cc58b55831ee79860082c742ac6dc590ff4820641832085d0bfb87f642b361d9b2cab87aac2b56156d3b0082e1d52d24900c53cc7a84c4d1f2798abbaeb842d9dd2798400878b428aa94410fc4872d43f6253c0de3cc27bc2d3e1df7543c7b1e639d6095b0b9d825ec2e0e17830b1a87f343e1208690a348af6b08f31f87373f852ac2ada2f1ccc3cc5e8cadb9e8798bfab7fa350f3e75971dc877d520f2756b30b685f9b20f3756b1452781e610021e490fb282b942c863499134a820ac18560a2b04698734c2da61fd30b99829cc14660ad30b6c87b65e772468b1ddf859042e0208210ae8830a4a4fdf3b98400879243e6208b11ddf78ee6ee661f5f0a5387d5d4371fdb994d88eefb7b730c010ab1bf7644ace27473df587aacb8da1e630a23ae06545b25b2733608268c3e9208070609896fc29563ffb0f6687a6c2a7614bb0fda858e43d821ed4d0dce92e43dca09e5646c859d43e7ed2b90b5ca3ae5a972b938c75cdd5ac39fad9390fb3875142e8a1ee70b739f19492661eab363c8206c2c7614fb0f7d8221c288e0b47354d74ae7b9720ae7581cbf7643a8a1cfd12b39dd6c3dcddcb9e11c875151022147d04378733c9266fdd93bad752e615121d450ba2a3363497399395c9ca34e43e7e8819680ca62e63a3a0963047492e3c889e8811439cbe3645fe21f530a6982b4c11a61cd30b6987fcc391616cb049585dcc2d6615730a45828ad29b21e391550b53650ac187398e8e858cc3c6615330e998234c39a61ed30ae9872cc12e6088b041582a2c2a560c0b0ee5878e529b22aa142b082d0c127a1e031fd6634e63e7e32253112b94e4978a0816f29cc2f9439ca1769506c96d045249b9398edbb64e6102261c4cc9ce78e42b9e756b0e7e82035fbb2274712b387aacf7d614472e368798d7032a2d929df8513b3c739239671c823a577b1ce39d81c9b394475216757d34851f50c721f370408a20e30c73ba390408b0063747317377eec89d1c4acec4390f559efaca77e1447436c971b3247387d93672859d58473e439441cb10e540321cfd13a38959c3d567beb0a23971b43cc6b81929df85cdbc873fdd9040887cdb88738839781c9d32439fa27473df597afc3d5614472b88620e6c38a1f36f81cc73f545b1b0398fb382b9d80326f39263c8f97c2b6a08ab0b55876acf83633cb0a5587aac175615fb04c38511c2c0e1e633960a4364b64d87d98544a676577b30ae73ab5873f4101afdd912b389d1cb8361eab2e368798c288eb819516c94efc39cdfdd98ab19b1e4df7e08ab0e5585aace99233cb0a5582aac3d565b27061d857ec2df614470fa48a83c5fd62ad0ccece87643d422ff12c6d82b4c2da60a2b1a4c9289c28fa9ed8d0ece0764e48e8818c0ecc51f51032167525c7a7b67f5b2aed8f76cc28b511b1aed9bab58733c3b1e69392b759b1e43d56d991516c9efadd9b186d9dc0c8798bf5b37c1b3ab59b1e44e8ed9910f558733c3b1e09a30a239a004a77e7beb26fc68b664e8e334712b387aac3df60bfb0a23b3d63d9b31e630a23ae06399b30a2d343f633662d72b2d10f50b52c3a9b3093d434c653663a3a155d0eae8f654cd8e17e4fc6cc7f442fa231c104488524412a23260e46cda56cb91588d9b59a92fcdd221b0d9858e9abcc2ac590d98fa48a83df2d1a0d9bd93b884381b30a070ec397b042cc61e632cbc9cb0411bdaf5984f2994d39eb35b273df587d242cc62a0f6cb482a53ceb30935420cbee643e7e14a70faba95643d429d593063a4d6413a263d344acae5c4ba819359e1acac7042d72a818e1acc2a254c2234571fab8ade4dfed9d5984be889e42a9615d304e98c8245f4208170edbb7165c2e1a5598e6cb7165a2b260c778ac82744c7a689595cb88e3b4f681895993d299c9be2b381c153088fd5ba2b3147d113c8292c3c96154b046985b4c2ba617330b598274d24b26ac170b887aac1076163b0a23b1964f4ee0816e32cc558c439a08e10455872ac3b5649330a5582aac17561e9b04c382a6d1f319259d12c94b3c102da259e3d891d0550b2b9714e2c876dbb8b316b96834671662ac6274719a387aac29f60bfb0a23bb465a5a216630f318788c18261f930bc982a542c3a172514276a1662ac6356d0bb0822ac395616ab0ed5924cc29560aab0f5582eac3d360c3b04c382a6c3fb6144747ccc581c2cc61e63266982a543f260965060987c4c56b5fb998f248747412c61fff0f86be0652a32a6990f7e827f42bfa1dfd0fd382f5c16c61477734c851f44e8eca196514ad4643d5614af0a2385d15f5320a390accbc66412c23209059a8245c3ea6c7b10469830fc39161f8b52347c667bd323bc50b658272c11a616d30fa9872cc11662609205477a663eca0be50adc82dcc2ee608d30e6985ccc29a60ab3205479a67945260c6d34cc529d15321db6c34cc91348281fa998f4d8766c295615ab040382e1cae21ca99e20c87b6315331cd913a396764668e1eab05b58246c2e361f9b0ead8776c10761efb05fd8221c288e456b5cb8bfc65c9320961040b79267483260c70a3e871f42cfa22795a8c8292c3c96154b046985b4c2ba617330b598274d7e3226096c24a70642dcdff1984e8a7c637e3308015e8c879233e33fb190bd085985ce3222790aa58574c13a61f57190479c66c18e162d40148fb259a31fb19ed8ca9064c18ddb1984008792428fa227905258792c2a9608d30b698574c2e6616b304e9ad465da32bd198f98822c500522e3ef68cc98251a321d3ee68cf4a242d9d8d198b16b61243a5db5198e91b4b443cc595198f5090b650a3214a77c8c614662a9aafc8fc8cc747412c6941904be871f42cfacc19520ca28643dfa09fd0efe82f5c122e1c7f4d14b2864e47e3bc50fb282794801608d30fa9872cc28e60b731cd48c994794215b9049988de43cb216d30ad887fc411662e3ee50cea0642b9d8a1984008792444f21e4b0b6985acd78321f310458bf067c0520b66de0cc9824102e9c19979caa324399dac19abaa9ccb3983314770f8b87d9c66f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d350b6c966cd9531c725efe282744394ebb25cd92b6c96f976bc84cd92c55a4112a09e915e09015414361eab05d58281c3b0e0a475e9270c963fea946904b096a7b7a4b080111e0a6a14b3b234c143d882f0c3d42cd850b318228c763eb0d97492857dd824a15010b9387fd5cc51e9258f248258c2f8a1fc50e77872dc2fde09af6994a38a5f909c1258afbab89428ee16b704db8aad5dc4bdc590f9b6b89612c68e2978128227d81b217af04978537c3aae16df046fb14443fe279730438abd65970a6b3526368c47c2e661f3304598234c39a616d30e59851cc13e60b8b043985bcc3b16152b0499b1095284a8b4532456509610861c4327859cbcb884b1e497edcbbb14bbe6555f1ace855943b52748f27239ee1be04b08010e8eb4ca43fea80250f4a82654f0f18025eed49ecfd2d8a9468efe2fdf15b38a15e95fa28279c2e8e97c4fbe2c7d1dc38a15e96f6265f17b38a1569044a857a55e8a2bc1202a8245c11ce1de705b38286d350a1eab2cec82eac3d42cd8505038761c182e0a470bf3b7164698216630f16a1ec561b20ae71d8fabd64142ef4a94e00a38a417ea22792dba9bbd3b38b78d96f62667177e8adec570e2985b43ece08e70ef3a8a15438ac8c4f0e2c2be43e8da1c5857c87d1d790afb4515326fb16889edb44ef62ef214d1261f46f762c20043c9231c104a897313ed8bab450ba2875156da196c58adfb2e1438fda6c5b063ae5c5483186c58fbc853e518c1bac5c56287f5c122e15e96142873e4289d8ac5d7a2ae5c5918af0c50ba287515618a0c010506bed1415f21cb1055885ac42dae175705cb87e5c2c5a4793291e87aac28fa163b0a238798cd0a61587252982aac29b66b1ce462c2d5d3e8a17e6f862e4315618b17676862ca995850990c58600bed1415f21cb105589694c112dbf4584f4857a43ecd9f45857cb0a13de8b0af95e426bd162e2a16e90af4873a43e8e1767187f65d162e6214c70eab82d9c2bd2fb4584e282be5ceb1db458a7cac5c3368b2bc15e427ad165d7e08aad5a2c7a84394e9344c5a2c7a9499b63881160474d163fc21f46c9a2c558c3ffeed450ba98754c12a60c1f0609afb84288ded458ab18d325bd0a0a895ac2a3614104a0c2505128589411de1ec90f718578ddc8a1df50406858343dde15e7743ca62e4169e7cbb363c8738439560aab0f358556c3e0e16d13a747b916163a17830e6c951555bc26c790ef0873842bce08ab0e55876ac679608e90a5582aac175608a30f4d8516c297615fb04c3879ac15d60a9b0aad85b6c3e0e1e870b038798d170a0bef5c2285e8c3b461e5d0fee9bc943d9a1583048e82254526e70d2dc22c7fbc11120a2d359aba4442e6608d30fb9827cc3c160b8b65c2abe14112a1f790eec82474169e08450e76aef835f0b0b1d6bc28e584107a08b9054775e16163a67790f2e877e59fa209bd0bde85be42b5e1c790ff88d844169dcb858bfabbb63170b0b1d049187974137a17bd05de9bc943aaa1f8d0f77854742fea08954c5c871e4169dcd85ff70ada131b0b8e857ac2df2ed8509b58584008747417d217e9047bafa1411ce08e90e7e9b1e4df7e74c9045585aac3b561ff705fb852ac3d560bab05168261c288e16077dd86fa162c1ad684ef42f2064153ed1e147429f2ed50f18e8595e0afb841035b68591f29b1e3ad0b15e91ccf65a1610220876f342fa1e5c0f1a6858f75857ac29561eab0fc3858ecfea59a85850d8b3fc17560a4721bc62a16163a1d8714259f7042cc592858fff87bfbc50b17152fdf68a162b8a6f38e142c2afc297ebc84fe42c7fc4f465bc858afb82a7d390bbc790abc875e416f215e50b7285a7d510a14f704f38753c391ec7b1413894b643d565b270452940a3510bfd056982824d5aff2a2055a7cb02158f62a8190a677021618020b1d0ff4820641832148104fb855dc12ee920505069a4ccf3ea1f91054499ecc3d560ad1291a851f429d620b1306382294164a162d0f16823c4cb99d305e182a3414141a6bad63d870c1629cef0190bf37f4162cead90546828539c2fce0ae70e7eaf6e31a0bd5050f7b85834d759d505ac9c8263c119e616d413894b643beab9713f6376416126a0bf56bfca881569f2ee050abb8265d280ade053063858b43c5af279056790b648ab1de058a3eaa8148e81ee05860082c75b8b21fe9040c8525c2d02085d490282a252ff2ca050bfb878b4c18e147d33d9aa81714f2e978e502c7c35040a456b0f55822ec2c699205859b82f858031a2058b63b15a43b8d8205860082c7569f2a4054a02b71643fd20819060c8520410ba5a29059b650162aeee1710f9b690161512e80504cbbc9e514f2162d74bc9831bd00b0c01058eb7165dcf21fe9060c8525c2d02179d042e825dc28fa97f93063858d42c5a08bb040787aad3af2e3790b188eb63aff31e0f650c65fe618020b1d5a7ca47e514f2e9793063858b43c5af2796e2cbb9e43fd20819060c82864290216810bce8217412ee080f0bfba75e475b20a310b18b8de43d561edb059d8761d30f20ad54a7cb27e42c46096d0a528298c3e720acd15d08716b93f3b3810af68268dd8f2f3810531647e618020b1d0ab1915ac3d5616ab0a758566c39b61edb059d871ec3cf60a070ec3965fc3fd20819060c82864290216810bce821742aee0977056aa53e4161a170d423ca61e5f9f20c13182e857b44fd6ec78fe7cc558c15c64629101e8588c12da221b0a8ebb1a4a049b4f98a73a67a415cd94f9dfbc915ac3d5616ab0acd879ec3af60a070ec383004163a15632cbf87fa410321fd90a3e9831c2c5a1e2d0407b49a42fedbf79860082c7514f2e9793063858b43c5af2796e2cbb9e43fd20819060c85e7412ee17f70407a75e42fb20a310b18b8de43d561e7b0ebd9b804c592b380f1bcc558c2f060a5b0583852e43e7214930b81675e63d36099b0acd8766c29560aab0f55856ac2fd6173b04bd87e1c3a76167b0f2382fec170ecfc0f4bcc51f444f20a4b0f258552c11a616d30ae985ccc2a1616b304e9b49e5dcf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x149efaaad031c2fce0ae70a73b91a3caab86550faf69556163a15630bc187f2428ca0a950f928304c17da15a30e298760c3b3a1cbd0ede8c84438c60c050b029aa7c2889be55860085aac140e45530bc08d3042eb24f1efb2ac20043a3a1f430fe88290467e6c110e32acfa64157d8655d52a87e9dd4aa09d10ffa912ebd4ab7933048b6a9571b62f2550a53a8953e4ab08010f2487cc41162fc192c3e689563bee9455055f85ab558aab855040b6715615ce397f43e46b1563ece37710b5682adc3e6ed6650b9b6515616be0be70b56ae1543d6d84558f9b87de588d1b8558474b0c93b0ab15991ace6615617c25728f42ac558d20aa0825061287c7c2bce17537f0a64156157e17536fca878b5e34a09c55362b6713bf2bbf4557cabee943ecdaf958ae296eddf74a4aa75cb88e3b48afd979585938555c29de179f0aaf82d7c17cedb958ba9bee93372b169f0fabaae579d2acd950ee4820dc16aebd95044b82ab52e2a1ea10bf09c91c2ecdbd95c40885d9d3b2bad950e56854db5b2b1fe14b8a73656157e08bf42ca85f243e4ee1950e56a5c551022d344c2cae66543efe1cdf6ccac72b582299995e8caabc557c2a97150aef87a84e48eae94e8cac20b4395a6eeaf0cac5f2438ce0967056382ab5d62a1ea10bf09c91c3e8dae958ff082c5b9d2b09e5554a854dc3ace1dff047f85ffc3bbe1f1f564a820b42a5a52051eceaf59412fdaa95d14a87724106e0b570e56a5c543d42724750f068a563ebe1cad564a85f2438ce09674b8a827155689ac95d78aa7c5574c98c95849a87ab5692bab454b8a75256395a0abeca4ac5d4c2ffe2c00d24acd324117e8495d44a87dfd822a94694c4ac23fc2ea646a8d44ae5c5528d21563704a82094184a0b1f67f278256157e1cbf0ba9b0a13012b1fff0e7f85bfc2afeeb14cf8ac2dfc3efec114d78ac7ffc183e1e1f058faec536e2b0b6b040d885332e2b1cbf758a79c56138a9414d38ac558c17f6144722598a143762b1457047b823bd8229eb15846bad454157dcb1585ac820e3162b0b1d0acd8281cc9661e5d0a4c820e3462b1d5923e070c56180208a505c896964b151dd158ed5b4044f31ded158f55856ac140e3fcd32598b07b6a2b1ca74a8a7545629f215c6ca8ac57bc6992175304e2b245412f24ad90afb99c84153e30bf608a72457850a9a8515e07c4562d56169b0acd8281cd11de115c34487f23422b1e39146470456167e81158af7af853fc2b15e921be6f8563ebece1504f487365182a1db6e70ae585439b28c150edb87b15eb0996158f8a8525458021f8704238511c388e0a470a5582aac3d5615ab05d587bac3d360a9b0b558281c1436cc1532599b1e5c0220a390b1c9253cd98e1736e60ac7365182be4154d727d05639b23013055fa50562ea6c724f20aec795f7caf7e52528857bcff7e8015044a8af0410360c1b0f55856ac2d560a07363c992cc7f9a494f0e73600577fca2a65700c6ff96d8f216ab0f558511c5802d0c4e7f2c579d1fcb80e50f8f7df962ac615ad0ed68585c2bd2160d7fb2af3941439fbe584e8823a507ca1d7f49f285fd4971e98b9047f879150bca1f8ec9f2c20fc101afbe154f0a439307cbf9e50af7a37955bca0c3f0406bc7835bcb17f565728ef131bcb0abf0ba982715764a1df534ada62e4f976d4b8c2f2c53e5a971f9e584f2bc7942c3e1f1f04e2aad159a2217f525c77c7963e7eba64d8f2c74743a3e177f044e87274f9b690196772823a4112a5d150b1f85fd57d89cee5eb728af05850a175305ff75b9610360c1b0f55856ac2d560a07363c992cd67423fcccd72c5a7c2bdec4e57e7272b962d961dcb04698574c3ea61cb30e999963b45cb16ab0503992ccb9a5fce5859fa739379cb15fb6e72c9e2cc9659ce5ea72872542e2a089515e08206c3d5657daea72ddc24157e09c532b9b0a1389cbd8e50a4a82c54c14e8d84ec72db1e42d561eab040d8511d31220b3f160092945850990e58ab1856b43b5a99e0e072c725480a980e58ba990df3fecb1fe10b0682be533c215fb05fd852ac3d5608ab43326dd9616de5ec77b7087aac16d6081b0b1d853ec3df60bfb0a23874c416622c0149b287d242e523fe3677064d963f9214650b34b9ac41529836585b58206d50d1bd6584008294c15ca09e505f28d2655eb2082b051587a8411a616d30b9982bcc15a614f317f88bc7c2e2e15e90b0682be4b1660b6f2f638a075c622f6e10f5582dac2c7614fb0f7d82fec288ebeb10f57821c4dcb58e6593048c8256ccb1d457534759962ef2a818cb32c25e42af21d79723487f3b0ccb0c01663282c7374cb0a530fb282b9413ca0be51a4c89a5410560a2b0f158234c2da615d30fe985ccc14e6150b05698792c3d66b465055f731962b360abb05039dacb68cb08bf58327519618021cfd0b0687f845d021eab0b558566c157651a6cc32dc0143cda1eab0a8e85aac6ada6e7cd832c72fd714a9aa57ad2a1e945e3e5d3328009ef1cc782a7a573d28fd942fce0be70f7385b9d368a374d3e3279e97cd0a4df6d3d2c57a44ecabc84c3d2eee95f74b09c56b926ee97574a09c56d9266e9612920c2978346ae9618020b1d0b8a82254578217eb0a55852ed5b4a1d9505ca8527c17ce6f2517f8877d4c28dada5e392877d5414a85a0fad2c24d46412c1a550d2b66946ee2dca50b4f82715b8b21cceecd2fc694138ad72505f3b1c943beaa6c4f8d2c5c542bd22bc105f396764182da1a58f16994d3834b7a6d4b928cddcb3665d330b16878b43bea1ff531e08fd95790a0a150af49015417ce1ee7050b8305c3d5617a3454266a97c94a09354e529831c6026bc856e5287de5ae4a0be70fb3a67143beab9717c0c8fd5bb94b377132b9672962e2a089504f4afd143d6e1ff51bb8a5c9588d21f36f252c2715b64a089504f4a3c945781b8a58b21889e4138ad7253e5daf215368a09e94792b029417ce17e75052ead1459fdc0a5840087924971e2ff10fe885f44d83e0c291f60925e31e4b09b70f5ba3a1459fdd7258af4bbd132e4b) (ReplayFast.packedGroup 6 0x16d30ae985ccc2a16092b051982ecc38e617730bc58712c3f9616b30ab9828ac13a626091a4c8c8242d3e0abf0ba9a94353cf2fd0d46fa8271507e9fd0d84008792410921f893822ad994c7828df54306bee943a5a08ad27aa85afb4a1b1e450eb2823942e8a1d4546faa0fd56fea9a0d0b7387b9dbc1a0a150a8a8225457823bc9040d87aac140ebcf522a97783738aa16b90e738558c29f2e7b124f7878e438ca1eab21e98511c7ec230c8c306c285c3a5ae28555baa5053341b15e97dd282be43a5adc597606871bc2e5eb1b15e3887aac103608870a2382d1d05eaeef50ab17b037501a1e890bf8877c4b4b620390414a84542a9e094f58d8af1c43d56081b04438511c168ea554d406c20043c922e3f0fd882ec42e0217490eeaa00343aa21ccec006c258cf7b61ce30b5188fb4151a148d0b46872d438860b12dbfac558de34ab3f57dd282be4115adc590597851bd63eabc710f558206c110e144705a3a7bd367eb16e7060b822b43a465e8b0efaaeb1307eb082d0b9a878b42c5a94157dd2bc6958dc20a16c6fac7fd456f286c553ba757d713ea1e570eab824dc2ea61cad04e2a5c54d8f216ab185f87aac10369b44c4fac5a7d59ea1f5ed8fac30ec2c761e3b0a5587aac2b5608ab04038566c6adafcd0cf7ae0bd5ddeb1c6506098788db5ea17611ab6822ac29561e9b04c38718c170a0ba32ce987f63b5eb0b1d69688718c170a0ba30ec285e1414721e9b0a5582b6c100e356931d160bd6152a172552aa6f3d6163a5f1f5f2a87d64c13dacf5854fb61d399eb1ca775ba8235c2bee08bf1a6482cfc3eaefb750a53a1dd4126a0abf0ba9872fdadaa15ef5bba82f9d7eea1f675fa285715e82a1df55cb8ac1a4954dbf758b16878b4142ecf7504e2b1dd39eeb1df504e2bc69575c1b7758ffa8ade42d3e657353baea064399dc7758e6ca50530eeb1cbf78ea7edd6105a14a765ba824d5c869eb7584e8a2dd356eb1df5637072dd7a92ab1d4c5bac20043ffec5750e8085cc428ae1e570f6b8575c2fae0a374aba8755c2c1ac93542da87c5c3e8a09370e56b9c532aeb09354b70ba4d4126dc575860087ffd54ea0b810e5882ac43d6215c90ee48725c3bae08370f1b857a5d4ea093546d8854dc105a1753573a8225c2b8a90c4d73ac58b43c5a16d70e6bb99d43bea09c55cb8799d6163aa7150f55879ec3af60a070ec382714d1fdea75ceca82d5b54eb08bf0ab187ffd30ea15ad0ed68569c181e179f0abf87dfc2bd2b875049aa36c411fe082d0ba9858742bf60bfb0a5587aac115608070acd8761c138a597edc3ac737db0ebd995055f661d7176a85b50f22857dc699215e90a53a3ed563aae4350416a5e542ac6efb5041283094163e8fe4f7dac2afc2ea61cbf7da263ed6126a169f4bda82c7da26997b5cb1a85d143a8aae3505b787abc2ffe0af90ff0a04d5fdaae3116f6a62ed63bea14a7715a879142bee34c90af485834141ac5b5721a820b52f2acdb5058fba1539b6b0abf0ba9a56d43c62c8b55e42656d74b6a1e3f6b92696d615f28494e2dae6e542ebd85b5dcda857dd5369b9b58400824042c4e0867625a6a6d7636a1e570a778297d8969b1b5cb9ab86d42faee734f0dac558c3ffee2b5451a8204c39fe1dff0af485d4d256a0af904e2b4ad42c5a1e2d053f876fd30ca0a3f05faa92546ada08ab0b55852ac3d5615fb040d8547457d2091ce95adbdf438ed92b5cdea87b7bc56b8b35739a877dc2ac61fff625a82094184a08f70477853bc183e0b1f0f8fa28d42bd21753041690df3896b34c90af4aa2d42d2a0af70aafbacd416bda8b58e5fbc2d3916b09c5641a8d5b3e16b14a70e8ea7cd4133a1d5f0ba9bee94105a16ad0e56901f42d6d9f35c79a857dde9aacf35edca82afb1e6b09356b9ab84d4161dd735f8eaa5cd6105a8a34f39ac20043ffe1d0105808515c2bae0a37049bbacd7146a17530416bee93166b1df50a53877dc3ffead35047b823bc29de0c1f058fa28d42c1a082d742a82bbb5a6b34c90af4858342bee9535054fa28d32a6b082d429a8797db72a1d5ec29ac2afc2ea697950e5fbed143ebde9358ba9820b52e89c935855685f852e29f1358ab5b73945b79d1358477b66543e3de13584e2824d4395ab494c09ac5255fdaa2c00df1ac7ffd2d09de358408a5c533c6b1e450fa2a50535c6b0b1d0ba9872b5946a0a5d4bea9ddf32c6b0b1d055f85d4c395aca35052e9ddf42cee971504c38d2047cbdca358b4fb6653146be835049ab10d411ae08010f2487ffdc86a1f3104588515c3dae15d70beb828dd2dc28db1792ab80a4c18e09e90f8b790d669921cbf6b6a710d610021fff04808231c174e16676d6a7a0d6294e1cd9441a720d7d68a777cc41ac7d5c163a15630fff877dd63aac3d5052e87b0c13861de305f1878dc2dfe17ff0e7e827142ea61cad0e31a5f572e2ac9e104c369f5745ca72211d1e8d8f43d56949541b266f562ac61fff0409873fc3bfe15170ba9872b4138a15e9057cb519387ab08bf046b85a7dcbaa301346ea87ffc2afed995047f63756157e1fff5a4aa3254395a0876f2eac2afc3ffe173f0e56a3053f3ab4729056d85b6c29560aab04c38301c108e5632f8eac5a7d8229b1d58fff82b7c293e1edf0e6f82d5c2bbe96d4ff6ac511dda2a1c46ef6afdb8458a2f6e10f5582dac2c7614fb0f7dafac3adabdad50faf65b57022af4d5632a877d50b420a0d55ca85d7bb5ab8db1456a8205bd5ab09790abcaa0647ee18ad585bc87fd4294e37710efbb33542d3e08bf0af782cfdb9a9bcd58b5687edbb9ab0abf0e67827143ef2dc58e66ac5584eb0e608efa6ac20043c9209630416a8d54144e0857050f855243a921f630e77a36c413ce171f05bc87fd43a5a08ad0b569fbac2fde1def0e5b859d4501a308d0474825846cf2150b0e8582c2c2e1608d30e6985b4c3da61f5305c58512c2f961d8b04258532c126614b3666c827943a8a2b850b8087ec5eca9a355f2aa825e42af21d7905bca35555aaa0aef7aaa6b556f26615e77aaa63557adc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed50bda647b618020b1d39a9adc543d56159b045d82aec10720b590eac879742f021f551d2e6dbb63a3a0b1d1ece87f3c3c9e097f5bb29cd4cb8fea7d50ff8adc54c9661cc50f5587abc2b36087105c485ccc3e6608d30e6987d4c13e60a4b0b79b53b42b3a095d041187974a2a6cb14ea76c28f43946d855458a693b62ffe96656f46613b7775a08bf0fffa03b413ae0a0f05cf855fc2efe884d5cb6825e416f21fb75fa287b15312980ed8efb8235c3ffee16d0a7f82bfc2dfe17a7060f87e7c10beb96d043bb55b43c2e1ee949428571417c20af94d42a8db42c2a1d155342b44442c920a490f558a86de229a36d860089d1c4ace3e070f558592414920b6b5bd8b845410d20a09794495ca3aadb1fff05bcb33d5b2da097d404aaf8d415bdb96d8544a86b3b2db1fff44b6a025415be9e6d5f1a625b6126a1ff519bc939dc3ef2e468f0b6e29b534dade6d0f2f8779c16f2de8cef36c72fddcd99e6d8408a86b3dcdbde8d04bc855e43af20b790af285b943a2e0be70af3b69b413d28c6d6f1a85f9bb4dbadad0fb3669b63cce09670fa382de577198a6d8600827442bd2b46d0ac0854443a221e6704b3b31b415121d6770e28c04c2ea69854e636eb6b4158d8c6d849a929450f59b46d8e6c82be508da14ef04af8557d9e69846df0d6a41b411de165f0f2fb7a342af2174f0b47a46b508d2fba5055f641b62ac6bfad041283094163e80e5055f6feb694a21cbf6f46855e42bca16e56bd682f3d88d209deebd6e1eb4119e0abf04c7a11a5510987adcb3285d4d5109bbad840087ffc2a020a11046385b1c2c4e15270ad382e9c10ce16676f46825e42af20b790ee385d1dc35aa8190b936b6b63ffea1ad0b4a8749c12ae16f7047782e7c3f3e145f0f2fb3a3412f2157905bc85d3c2d1e1de70af4a46b508d2a7a5055f646b6138a1d5ef0d6c24d55b29a1ada528bfab3835b1d7904beb33d3fd5badcd04bc855e43af20b790af285b943bee0b1d0ab187ffd325a145d0b7e82ff42ffa08030ff18204c38ce083705ce87e7439fe15170ee78713cd15215e90f5585aac2b36090773708d5b428fad0ad0f6f858346c7a3bcd0ab5875ac29560aab0bf58256c38b6a8ad0b0a8745438f215d9045c6a2b7ae5a20bd0b3c82294650225d0e856c5e0c126a45d3057e858b42ea60a7f6b96b74b5e65a14ab1b1e82474417a17eb0ef6902e3ae5b1fe5053293d4d4a5a14ab0ab58516d862a08b90fe4857643fd636d305558556be65bdd2d0a5585fac12b616790e3c830c415a215d9205cab9a3ba5b0c010ab58516c18760a956a96852e5462a17d8ea96c3004113217392c54694b62fd6095b0fe48db4c172215d95734664b63ffeb12d04eb855fc2c2e15e94c4a6c4b63ffed3cd7b1685bfc2f4e1dd7060f8217c3c2e09cf5716824d588d1ae2d8fffa02543fc20adefb16c3005405a0b810e5882ac42d6209c90ae4878dc2b2e1e970bb3857a5145aad9505ab628b6126a15370ba9aa0b42dae9c2d22e9878b439ae64290f55b9f254e299c2d8a3e8790c44f2f9d55cb88292c3c96154b0fcbafa3411a616d30ae98735c2e6616b304e9878b51cc9a82d8b169e4cd70d2147d113c82e5d4f92a18d0e6b680b6394eefcd0a778557c17ce0b5f0ba9b5c93df9b15635de6824d4157e175363e682094184a0b1f7f0a8579b8f9bfbcd058bbab53f79b1cbf53d26ef37e79a15df057785f9c157e15e90ba9a7213e79b9715574aa6b93a79b1fff0a3387f5c2c3e1c5f04ff853fc2b9e09173fdfb11a42dbdadcd8efbb57343e7eccf50a3ea5733ab9b0b7f44266573611ae08bf0ab187ffc157ee4cd0529858543a2a14950ba98754c12a616ff0bd38307c10be0c130fc38511c388e14ab0f55856ac3d3608db0b558281d699a0935113c859f412fa0a4b0b258792c2a9608d30e6985b4c2ba6dc590ff985dcc2d66157304e98273c4c1232096e6699a3c6ada1e170ffab6e33b99b1fff0ba2875150c2208af0b37af3d5f9a1b4cd8fffa0254d8f20adef266eb5343bea08d7045fa21343e7e0c010fffb33d428fa1643406685604179217a704b3b9c553c6a097d52c6603363ffe934d0b7f8307c10bed84d049a87fd444f2167d04be87cd43c2e0a4b0b258792c2a9608d30e6985b4c2ba617330ff985dcc2d66157304e989825ac99934d858e8558dbd1a0a5d0bf19ddf43b0e1eab607293c9d3f19ad4d845fa2134397e08d70fffb213429fe17a7060f8217d99ea147d6c26824d444f2167d04be8292c2c961e4b0aa58234c39a616d30ae985ccc3fe617730b59855cc145609d313048d2646412d64d70268785bac9b1fff057cb7164139ed44d4f3c851fdb89a166f4732878b4137e7f41462087aac130e0b870a23852ac2b5660bf04038766c6ada668eee26d24cc2f46356d0b318261c170e14ab0ad59da3ba89b1fff0ba287514115e166f24998d5b5a5a26ecaec26c7ffc15beb4950ea2a6633909b1ca76f46621363ffe1da704eb855fc3efede8cf026c7ffdbf1a0b270aab8217c2abeae8cefc6c72fddf199f8dd71a8577bdf1bcd8d049a87cfd99ea2b7904be995cc11ae1fff5dc685e9c183ed069273b6ee36394eae8cedc6c20043c92ccf5113c920dc56f20a4b0b258792c11a61cd30b6987f4c2c661733051985acc2fa21fd14dd29b07b9b1b1fff046ba16354b1ace8d0a7fad25415bda58d8a33ad2543e4d858d8ea2a66355d1a146758c6666363ffe17a7060fa02542cdeb531056f6c6375d1a1f274b8ab5455ed89a18d99f58748c29b6731d0f316fa36e172a714ef46c2cfc2bee14bf5746c529d9d1b1f3f0af7b57d4126a1f57444682a7d99ea227904be8292c3c96154b18098234c2da615d30b1985acc13a6ac8d05af87adc2ea616ad7dd2827a417ce9c850ffa8ade4aae5ac8d855f85d4da91a1df541e4a5053a91be88d6c46827a42d5ac2850fbc853e4f76ea88cec46c7d9c56f28454f446e0f25f749a88d8fb385ab5a189888d854482a7d611bccf50a3e889e412fa167d0e3e8292c2c961e4b0aa58234c39a6) (ReplayFast.packedGroup 4 0x15a705cf85e7c2afe1d7f05bf85dfc3efe884d04bc855e416f215e50b7287b3c3f1e16170af4abc743e5e1cc54f8e8737ca7a608ff0ba985ab4115a50b90fdbbd1a558119f1d8b0687f853439af1dfb8e8737c395a08fefb8eee1a579aa08feeb8ec7ffd3a3a16950a938217c38be0a5f04af8557dbd1a0b790b7282f9dba3a149f29e982d7c44f216ad0e96822b43d6e1d9f53e48267bba3b1cad05af674763a3a1fff045fa64743d3a08c30e8f82bfdbd1a09790abc875e4179ec11d04ef872b417fd991d9a6482a7d7c3a16270b33b7a3412f215790ebc8771d023ac11d849ab91a3023b17270e568559b7c3b1563410e82094184a161f058fb7a3412f20b790af285b942bce15e9610e82add543a0aef0e5687c7b343bf1356e8a8ef33543b093539ebae1a43e3e147d051785d4c138ab1f5054a708762d5a1f1ec10ecfc0d4fda0935527685d4c3a5a08ad620e859dc28eede8d60d6825e42af2301377127107639b209c50f9faffb5203ab08d6b6a825e42af222796e2c85b3d4f920acec80ec79fc2f7ea7c9113cb33d416f26b66dff6c2c742ac616e50f72b7a3599ea1ec304e18770c3cfe17bf17e29b93b4fdbfbed6f46b52542bbdfbed84bc855e416f215e505b2853942dca1f5f0e5687cb42a5acded5fa2859dc3e6e17370fb385835bbdb1fe13910971fcc966e5ece6f6c5c5c2bd2160d0ff0857fc2ffeb6ecf2f6c3004163a91ed39a9822642932b71521d685e043cba1eab041a82cec1576)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14970a2b8795c3dae15d70beb828ddbd1a09790abc875e416f209970b4b82d9d823a15e90eabab6542c1a1f2d0a96b77b3c53b09ef4276820b43bee1ca7046b87ffdae3a) (ReplayFast.packedGroup 0 0x2bee08010f2487ffdc53a0b010b9882d24298e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 78, 90, 113, 120, 155, 169, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h78, h90, h113, h120, h155, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b56 b60 b77 b84 b96 b103
