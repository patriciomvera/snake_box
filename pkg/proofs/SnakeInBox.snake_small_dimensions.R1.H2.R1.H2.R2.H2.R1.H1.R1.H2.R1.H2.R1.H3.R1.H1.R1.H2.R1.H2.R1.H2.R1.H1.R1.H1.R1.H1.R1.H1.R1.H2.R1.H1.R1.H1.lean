import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 101716168319113)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 33538124849165) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987297813) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107859607) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 121509793849485) (.fork (leaf 114912724033677) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 44535523123217)))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804250415255) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 136904298930377) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824881924623630630988))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 141303419363561) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775554745)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727731888189)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4211023)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4292973) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473273) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4522495) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e71078c78dc7ee308b717b8c32046ee3247113b8cdb4476e317ab15b8c37ac66e3080911b8c23247ae30c2d16b8c5db46ae31efb12b8c59ac72e308870b414a5c63f6231718b92885c6108e3e7186238b9c63c8e36718bd5899c610d63a7184b58a9c619f632718b2d889c610363c718fec8b1c61012347185328eb4248e31fad1c38c5a0c50e30b071838c5c1c40e317ab1fd8c21ac5f630a5b1bd8c28ec4f6316bb1dd8c20e4576317b519d8c2254126923b195688f6c653622db194988d6c62d7625b184358e6c62e0e168294d8c7ec463631ee310d8c5ffc7d630c451758c59146d630aaf1358c7abc75631eef1558ca20465630bfb1158c21ac7963165b1658c924469630c391258c7ea471630d691458c5c446163082f1058c2f147e6316051798c24c46e6309611398c36c476631e731598c78cc666316f31198c5a2c7a6317cb1698c2e246a630af91298c248c72630a2305964a4c6426235d09898cbb44108d21319fe88f8c673a22e3186008d8c63f6226318b928e8c615da2a31840a8c8c6182a2231854b8f0c63f6a2c3198e88d0c61b76243184048e0c62f56283184648c0c6185a2031867d85db27fa30c0117e8c2bb46fa31fad13e8c5a0c77a30b0715e8c5eac67a30dfb11e8ca2047ba31fe516e8c3054126935d18fff897462fde39d19f688a20253a321d10fda4c7465da20dea90e8c2ab42d253ed186fd8bb462f5636d1858385a0a4da308c91d68c30b42ed92ad186008cb462f0222d194408f34617f62cd184358d34617762c109268c7ec471a31e831468c2c1c61a317071068c7c1c7ea3088717a8c5eac6ea3086b13a8c29ac76a3166b15a8c2eac66a30deb11a8c296c7aa31f3b16a8c36ec6aa30dfb12a8c211c72a3174714a8c33ac62a309db10a8c5aec7ca30a071728c2a1c6ca31f6b1328c2a6c74a31fdb1528c7bec64a320911128cd14478a30bf11628c8c44782134518600891463f6238518b928a14615da30518f71881463ffe3f919a488be46108a3791862289e462c8a3b918b8b8ae46155e339186d788e461a263d918fec8b64616d235918bb4896461482399186ce8a646115231918f8a8864619ba3e919b488ba46130a3c909b48c30044d2317251d48c2a6455231ee51948c5d044523166d045a4f2462e4a2c918b428370a69231e4d1e08492463f6238918f718a246188a30918b2287f6241230c011f88c5c945e230aed1b88c7b244e2309c91d88c372456231f191988c21943fb1231186008f4463f622d118fff8d4463dc2251184f08e44617c229118f538c44659822111843a8f8463f5a2e11866a834d26c2309d305094984618023a118f8c8a8461932321184608884616c20a409e08cd04458231f2d16604d046180224118fd88e04615da28118fff8c04667c2201184048ff8657c22fe18ff28df86182a27e18bf78ef86185a093495f0c7cb4538133e1860088f863f623de184208b7861ae235e191508ab824bc308991cf0c7d042d1129e186008c78615da21e185b48fb862ed22ee185208db861b3a26e18b088eb863e2a08b49570c300465c31fb11170cfd0479c308091670c7e0469c30be71270c325c71c31e971470c355c61c30ad71070c22047ec31e811bb04bd86105a16929bb0c5c944ec30ced1db0c2bb456c31f9119b0c238446c309611eb0cda845ac32fa11ab0c20144ac30c851cb0c261452c3086518b0c785c42c309d71f30c2f145cc309311b30c36c44cc31e731d30c78cc54c316f31930c5a2c44c31fcb1e30c2e2458c317111a30c28e448c31fa91c30c5da450c30af91830c367440c31e231fd0c2e7414392fa18b928de8615da27a18f718ee863f222ba1864c8ce86153223a18bb48f6861b3a2da185948d68611ba25a18f948e6861a2229a1845a8c686105a21a18b498fa861b8a2ea1869287b926d4317251350c2bb475431f911550c7d946543166d129048a8618023ca18bd88b2863f6234a18b928928615da38a18fc88a2861a5a30a186c48828659823f2194e08bc867e823721840489c863f023b218f4b8ac86110233218f4088c866c423d218fb28b4862cda352184708948619323921854c8a4862ed2312186ce8848616523e21846e8b8861a2208b49b10c5c944c431ee31d10c5db45443082d1910c5a4c44430c531e10c3494584317251a10c2bb448431f911c10c2384504309611810ccf0440431ee51fe0c32645f830a991be0c5da44f830d9d1de0c2ca457831f2906e24cf062ffe23c184028f7061b622dc18f398d706121a25c18f198e7062f960b2c94e0c5c9463831ee310e0c23247d83176d1760c30b46d830a2d1360ced0475831fd51560c5a4c658308651160c7ed479831f0d05694b306180234c18fd88930613c238c185f0831d251831f191860c7f6441830a590f4c4fd063f622f418fff8dd063d4e274186cb8202276831fb115a0c5c9466831ee311a0c2a247a830a2d16a0c7b946a830d250b49495063f6239418bd78a5061b4e314185cb8202242830903055b4f9061206081e9720c240c3fed36419920899061bee3a4185eb8a9066f020bf69920c2bb444830afd1e20c35f4588317371a20c37bc1b39244184008e10617fe28418b3b8c106193e0b009020c82047f032b8117c0ca20413053781857689e0612fa3b818fde8367257030dfb19c0c5fec470317ab1ec0c29ac5b030cfb1ac0c5fac4b030a4719804e606100229818bd88c6062ffe218185db8fa0618de2e81848f8da06167e2c809340c2004750317b11540c7ffc65031f371140c26bc79030bef1640c25c469030b011240c23cc7103173305994a20615da3081843e8f00241030b071f80c221c5e0317ab1b80c59ac4e030deb1d80c211c56031efb1980c7ec446031ee31e80c7db45a0308ed1a80c20b44a030c2d1c80c5a4c52031ead04044c40615da210185d58f8063cd62e018bd58d80612d6260185838e806100e2a0184c18c8062d0622018bee8f0061afa0d9c9600c2004680317b11200c58cc70031f731400c2c0460031f2f1000c307c12e1) (ReplayFast.packedGroup 6 0x3a798fd88a9e62e4a32798576889e62d0a3c798fb28b1e63cca34798fb6891e657023879867d8a1e615f630798b7d881e62f563fb984358bee614d637b985d589ee61bd63bb986dd8aee610f633b98b3d88ee613d63db9850d8b6e6163635b9854d896e6101239b986168a6e6417231b98b0e886e675723eb9844c8bae67a7236b9852089ae62c2239e09d5cc3004557322b9195ccd2e4148122b986008f2e62c222cb984e085a2269730c01125cc5c04717317a9145cc244461730a310b44482e618023f3985768bce61b3a3739929c89ce614823b398f7a8ace614aa3339853a88ce61942168c9e9cc30045a730b211a9cc228414e9253986008e4e6115229398b088978262730c01109cc5d8444213e3986f58b8e62fd636398bd5898e614d63a39844d8a8e618d62610991cc300444731fb11e1cc5c9458731ee31a1cc7e44487336491c1cc906450733de9181ccb06440732cc11fecc95645fb339d11becc7a0c4fb30b071decc7c1c57b317ab19ecc29ac47b30bab1eecc37ac5bb31f6b1aecc2a6c4bb30b3b1ceccb36453b3096d18ecc7db443b31ecd1f6cc7d945db308091b6cc32644db308811d6cc7a0455b308e1196cc365445b316d51e6cc30d43f692cd98fd88d3663dc624d9986c8e3662eda28d98f66898a261b30c01106cc5c947eb30a6517acc7d946eb30c9913acc7c6476b308c115acc28e466b3262911acc36447ab30c5705204b5662e4a3559853287f624ab30c011cacc7ec452b3172518acc2bb442b31ee31f2cc7ea45cb32fe91b2cc7b344cb30dcd1d2cc5e9c54b31f97192cc315c44b31eb71e2cc287c58b309131a2cc25b448b3176d1c2cc7ed450b30c75182cc5e3440b309491fccc35945f331f651bccc32544f3316a11dccc34f45733171119ccc966447331e831eccc2bf45b3322991accc258410bd259986008e66615da299985838c6662e0e21998bd58fa6610d62e9985d58da661bf626998b5d8ea6614822a9986ce8ca663e2a0934914cc200479330c01164cc33f469330d7d124cca20471330a19144cc21fc61330dfb104cc7fec7e330807178cc7c146e3317ab138cc59ac7633096b158cc5d6c66330c87118cc2d6c7a331e6b168cc29046a330d69128cc590472331e2f148cc5ae4623309c3108cc29e47c331ecf170cc5f446c330bb1130cc79cc74331e33150cc58cc64331eb3110cc2c0478330b3106904b0661b7634199d2482eea48330cfb1c0cc7bec503317ab180cc59ac40330dfb1ff4c221c78912fe99ce88b7a26fd317d113f4c230c77d30bb115f4c298c67d3177311f4c2acc15553de9936885c925bd30c011af4c7ec44bd31e831cf4c2c1c53d3170718f4c7c1c43d308871f74c5eac5dd3086b1b74c29ac4dd3166b1d74c36ec55d30dfb1974c211c45d317471e74ca02459d30ceb1a74c276c49d316bb1c74c281c51d30a871874c7dac41d30a9b1fb4c2cec5ed317871bb4c7f6c4ed31efb1db4c220456d31e8119b4c35c446d33b291eb4c7a5c5ad337a91ab4ce5a44ad33c090bb64e5a63dc629698b368c5a6105a21698b498f9a62e4a2e6985768d9a63f2226698bb48e9a61a4a2a6986ce8c9a615a622699a348f1a6130a2c6984708be8268d31f911234c7c3470d308e11434c7ed460d32fa11034c30d47f53081917d4cf24419b937a98b9289ea615da3ba98f718aea63f2233a98fb688ea612da3da984a48b6a614ca35a98fb2896a6105a39a984708a6a62d2631a984b0886a6189a3ea9854c8baa615a636a985e489aa6127a3aa986ce8aaa6165232a98f9488aa63eba3ca9860b8b2a62c2e34a98571892a6128a38a98be88a2a6120a30a984eb882a617623f2984618bca612e6372985dc89ca61a660a8a9d94c5c9456530aed1994c7b8c46531e4d1e94c7db45a53096d1a94c29944a53082d1c94c5a4c52530ad31894c24f442530d9d1f14c2c545c530d950b6a4d8a63c4a1ee49314ca8a474531e4d18144a8a6180232298576888a6102a3c29860a8b0a65c6234298fda890a6429238298fdd8a0a612d61e5a9814c300440531fb11fe4c5c945f931ee31be4cbe244f9308f11de4c7d2457932c4919e4cdb44479317ab1ee4c2eac5b93161b1ae4c36ec4b930dfb1ce4c211c5393174718e4ca20443931e831f64c5c1c5d931f071b64c221c4d93086b1d64c29ac5593166b1964c281c45930a871e64c2a6c59931efb1a64c5db44993082d1c64c5a4c51930b251864c2b4c419329491fa4c30d45e9333491ba4c29044e9309911da4c29d4569309a10f244cd2615da234996a48f5263d460d9c96a4c5c946a9308a912a4c7c6472932e91066e4a5263e1a1fb498a4c78f43f6921498b928f92617222e498492828e26c930a5b1324c596c749317ab1524c21ac64930b071124c2fec789328810f414b126180234498b928912615da384986e48a1261722304984928812618723f8997688296a5f130c011bc4c2bb44f1331891dc4c211c57130a4719c4c5eac47130a6b1ec4c2c1c5b1317fb1ac4c7a0c4b1328811cc4c3724531317e714b84c626180221898fd88fa262e4a2e8985768da263dc626898fc88ea265be22a899a048ca262f5622898f4d8f22614b62c8986fd8d2262e8e248994048e2265102288984408c2263d02208986b88fc263d062f098b838dc263e0e270984438ec2610d62b0985358cc262cd6230986758f4262d762d098fb58d426153625098f7d8e426781229098bb68c426105a21098b498f8261a4a2e098fec8d82615a626098f4c8e82611c22a09844c8c8263d46220985948367278131f911604c23846d413409855d89026160e3809909887a0a50131fb11804c5c9440130deb1ff8c37ec5fe308091bf8ca2044fe308c91df8c30b457e31e8319f8c5db447e308871ef8c59ac3df52df18fd88d7c62e4a25f18bf389dc273e30c0114f8c5ec463e31fb110f8c5c947de30aed1778c7ffc6de316711378c7a2475e30d491578c934465e30afd1178c33f479e30d7d1678c8ec469e30c411278c272471e30dc91478c371c61e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b5840488ed61bd63db58bf58b6d62f5635b58535896d6113639b5867d8a6d618d631b58bb6886d63eca21789f5ac30045d6b17251b5ac2ffc4d6b08c91d5acf7a4556b0cfb195ac2bec456b16fb1e5ac8de4596b17ab1a5ac21ac496b0a6b1c5ac2014516b1685185ac2194416b1e651f9ac2eac5e6b08471b9ac5d1c4e6b09eb1d9ac286c566b0b1b199ac351c466b0a9b1e9ac2f3c5a6b17491a9ac86e44a6b0c011c9ac2bb4526b1ee3189ac2ffc426b25391f1ac29045c6b1fc11b1acf4e44c6b08991d1ac2ca4546b1f5d191ac293c446b08531e1ac78e4586b16931a1ac2b4c486b1f0d1c1ac7934506b0a75181ac797c406b17111feac25845fab17d11cca4df56180227d58b928ef5615da2bd58b9e8cf565b8a23d58bc68f756762a2dd584648d756185a25d59ef48e75619f629d5857d8c7562df621d584fd8fb562f562ed584358db5614d626d584b58eb5617562ad58f4d8cb5614b622d586fd8f356108e2cd58ba38d356143624d58bcd8e3562d7628d586a38c356153620d5841d8fd5674aa2f5599aa8dd5616ba275592128ed562e322b559e9c8290266ab0c0111aac5c947aab0aed16aac36746aab1fdd12aac20f472ab2a0514aac29d462ab1fa510aac99547cab0d9105204b9563ce60bb09b2ac2254116926558b088ea1274ab0c01152ac5c9464ab0aed112ac7b8c78ab0bff162ac201468ab1685122ac219470ab1e65142ac2c6460ab0bcf102ac5d247f2b219517cac2b4c6f2b169313cacc654772b0d9d15cac20f4672b0a7511cac36447b2b0a4116cac58446b2b1fd912cac5d643d313995935282ec2532b0bc304294c656740a0aec90cac30047d2b0aed174ac2ffc6d2b1fdd134ac7c34752b0d9d154ac7934652b0a75114ac3574792b1e5f164ac5c44692b08b5124ac2584712b17d1144ac2444612b1611104ac2ec47e2b0a4f178ac29046e2b1e39138ac7f044d493b158fd88ac562e4a331585ff88c5610123d1586f58b45617d635158bf5894563fd63915840d8a4562f56311584358845614d63e158b358b85612d6361584758985611363a1585cd8a8562eb63215861d8885615763c15867d8b056190e341584a3890562cb638158f3d8a0563e8e30158635880561ab63fe5863d8bf962ff637e586cd89f963c8e3be59b728af96100a33e58b4288f96130a3de58fb28b796179e35e584ff897962eda39e58ba48a796179a31e58486887963c9a3ee59b328bb9612c21e5e9b72c30044dcb17251d72c2bb455cb1ee31972c2ffc45cb24a51e72c5db459cb0bcd1a72c20b449cb16931c72c7bd451cb3fa51872c290441cb38651fb2c36745ecb0b5d1bb2c5df44ecb095d1db2c5c6456cb09ff19b2c2e8446cb1f411eb2c5d245acb1f051ab2c24344acb36651cb2c2f3c52cb1e7918b2c35e442cb16b91f32c7e945ccb09a305694d996118626658be88e99617622a658f398c99612e622658f198f1961a662c658fa58d1962d9624658b7a8303270cb17251432c2bb460cb1fdd1032c349415a53fa586008be9615da37a59e9c89e962e323ba585ae8ae961b3a33a58fee88e96107a3da5853a8b69619420b8c9ad2c5b8c4b4b16331cd2c2ccc534b1e3318d2c5ccc434b172b1f52c26ac5d4b0a631b52c350c142526a58f398ea961ae62aa58f198ca962e6622a58b198f29618e62ca592208d29610220c509252c3004714b17251452c2bb4614b1ee31052c29947e4b0d651792c59b46e4b2a251392c5c04764b3d391592c5c64664b0b5d1192c36747a4b167d1692c7f746a4b0a7d1292c2b4c724b31250b494a496106216789892c7e44424b08531f12c22545c4b08b51b12c34444c4b092905e14e8963e620db09512c3004644b0a411112c7f64784b1e991612c7844684b0d290bac490961802382585768a09616ba302586ae880962e323fc58ba0822d25f8b1fb11be2c36ec4f8b0bbb1de2c5eac578b086b19e2c33ec478b0beb1ee2cf7a410112dc586008d7163f6225c58b928e71615da29c58f718c71617fe21c59a828fb16790a2ec596228db16101226c586f58eb1617d62ac58bf58cb16103622c58bd58f31610d62cc585358d31612d624c5844d8e3162eb628c5867d8c3163e8e20c58bfd8fd163c8e2f4584b68dd163eda274584168ed1612922b4585328cd161aca23458b498f51615a62d458fe18d5163fba254586ce8e5163efa294585ae8c5162efa214584ae8f9163cbe2e458b8c8d91613fe264584b08e9162c9a2a458fa08c9163e0a224586bc8f1166fd20bce9622c5c94688b0aed1222c2324708b0c2d1422cf7a4608b16111022cae047f0b0cfb17c2c2bec6f0b16fb13c2c27ec770b17ab15c2c21ac670b0a6b11c2c25ac7b0b084716c2c5d1c6b0b0a1b12c2c5aec730b0a9b14c2c20ec630b3a8510c2c7e947d0b2a051742c7f746d0b0d9d1342c357411693a8586008aa16457232858b4488a163e8217189e42c3004590b1fb11a42c5c94490b1f651c42c7994510b1f6d1842c33ec410b0afb1f82c5eac5e0b086b1b82c37ac4e0b0a1b1d82c5aec560b08091982c30b4460b16111e82c5a245a0b0dc1045a4d416180225058fd88e416680a290584048c4167bd22105867d8f8162f562e0585d58d81610f626058b3d89ce2740b095d04294a8162e4a32058f71888163dca3c0585698b016138a16929a02c3004480b17251c02c2bb4500b1ee31802c37ac400b0beb1ffcc5fac5ff3081b1bfcc5eac4ff3086b1dfcc29ac57f3096b19fcc226c47f30cfb1efcc7d1c5bf30c6b1afcc5fec4bf31e471cfcc25b453f31f6d18fcc290443f3082d1f7cc29945df31f651b7ccf4e44df316931d7cc5c6455f30ad3197cc2d7445f31fdd06ce4f3e618022cf98fd88d3e64cf224f991bc8e3e67bd228f984048c3e61bd620f985f58fde62fd62f798bd58dde610d6277985358ede611362b7985dd8cde618d6217891bcc30047af30cfb16bcc5bec6af317ab12bcc29ac72f30bab14bcc36ec62f30a9b10bcc32647cf31f19173ccf4e46cf308c10520499e61802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34bd8520892f62ed238bd86ce8a2f61b8633f4985ec2bf4417b1eaf1f9ec258444e92f3d8f418dcf63e0e273d85358ecf615362b3d844c8ccf617422274919ec206449213d3d901e8b4f64c7a24909a9ec30044a7b1e831c9ec2c1c527b1f07189ec5eac427b0a6b1f1ec2eac5c7b0a9b1b1ecb9e41931263d86008e8f615da2a3d95c68c8f61432223d8f418f0f6160e2c3d8bd58d0f61756243d86fd8e0f61482283d8bb48c0f611520d9c901ec30047fbb172517eec92446fbb2b8d13eece74477bb1e8315eec2c1c67bb170711eec7c1c7bbb088716eec5eac6bbb086b12eec29ac73bb166b14eec2eac63bb1f5b10eec281c7dbb0a9b176ec7f6c6dbb0a41136ec2a6475bb1ee5156ece57465bb0ba1116ecc4e479bb1f41166ec330469bb0949126ec7abc71bb0c79146ec337461bb0c4d106ec2d3c7ebb1e4317aec24146ebb17d113aec2ec476bb1e7315aec25cc66bb1e3311aec34cc7abb1f4b16aec5b2c6abb0c0d12aec24342de9395d85768a57673a2315d8f4188576160e3e5d8bd58b9761bf6365d8bb4836724cbb17251d2ec5db454bb096d192ec7d9444bb39d11c2e4f1763c460a1c962ecf4e468bb2b8d0b8c49176138629249c2ec300450bb0aed182ec7a0c40bb0b071fcec5c1c5f3b1f071bcec221c4f3b17ab1dcec21ac573b0a6b19cec59ac473b0bab1ecec37ec5b3b0ceb1acec5aec4b3b1f6b1ccec2a6c533b1fdb18cec8a74433b0d9d1f4ecaa745d3b0a411b4ec5da44d3b0c991d4ec23043e312a9d86748ca767a720c98914ec2bb4793b1f91164ec9274693b08a91090492763f22389d8f8c8a2761532309d95c68827662723f1d84708bc763e2a36909b8ec30044e3b1fb11d8ec5c94563b0aed198ec2ffc463b32391e8ec5bfc5a3b0b671a8ec5d9c4a3b17571c8ec7d5c523b1677188ec2dbc423b0c9f1f0ec5afc5c3b1ebf1b0ec2dfc4c3b2fc51d0ec8fd4543b1fa9190ecae34443b3f2d1e0ecd6b4583b2c6d1a0ec2904483b17691c0ec3674503b08a9180ec7c54403b2bed1ff6c7d945fdb176d1bf6c33ec4fdb17ab1df6c37ac70d92bed96b68cfb650da23ed86008f7b63f622ded8b928d7b615da25ed85ff8e7b62e7a29ed8fbe8c7b612ba21ed8bbe8fbb63cbe2eed84ff8dbb6495a26ed84048ebb61bd62aed85f58cbb62f5622ed84358f3b62eb62ced855d8d3b619f624ed8fa38e3b6116a28ed8bb68c3b612da20ed85608fdb612922f6d85328ddb61aca276d8bc68edb615a62b6d86bc8cdb612c2236d8f828f5b63f863c4496b6c7ec46adb2ead12b6ca5b470d9396d843585aea52db172518b6c7b8c42db0deb1f36c206c5cdb17ab1b36c25ac4cdb0cfb1d36c251c54db1e471936c5db444db16931e36c359463292c6d8fd88d1b61756246d94d6831aa70db24ad04044a1b61802306d8fd8881b6575a3fad84048beb67bd237ad867d89eb62f563bad85d58b6b2575b0c0119d6c5fac475b0a6b1ed6c31ac5b5b2ead05204d6b63f6225ad86fd8e6b62ff629ad8bd58c6b614d621ad867d8fab62fd63dc49756c30046d5b1fb11356c7c54755b24ad1556c2024655b0deb1156c5eac795b089b1656c2aec695b3fc5054c492b67bd238ad8b088a2b615f630ad8435882b62d7608b49f96c30045e5b1fb11b96c5c944e5b0aed1d96c7b8c565b0bff1996c2f34465b0c2d1e96c20b45a5b08091a96c37ac4a5b0beb1c96c5fac525b081b1896c5eac425b086b1f16c29ac5c5b096b1b16c226c4c5b175b1d16c376c545b0cfb1916c301c445b0c871e16c7d1c585b0c6b1a16c356c485b17fb1c16c791c505b17691816c2904405b16931fe6c36745f9b16411be6c314c4f9b08a91de6cd534579b1f6d19e6c2524479b0a651ee6c35945b9b1f651ae6c2b4c4b9b24cd1ce6c9034539b0ba118e6c5d84439b1f411f66c797c5d9b0c4d1b66c7c8c4d9b0bff1d66c27fc559b1f051966c2434459b09a31e66cd994599b16b91a66c31e4179d24cd85768e33617fe28cd8fbe8c33612ba20cd8bbe8fd363cbe2f4d84ff8dd362c9a274d84b08ed363e0a2b4d84868cd361346234d9b328f5362d722d4d853c82f3a6a9b0bff12a6c5e34729b166d14a6cf634629b1f7d10a6c5df47c9b1e191726c797c6c9b09ff1326c5d24749b16e31526c2584649b1f051126cea34789b090d1626c2b44689b0bb11226c79cc709b09731426c78cc609b0d331026c7d2c7f1b16ab17c6c5b2c6f1b16f513c6c284c771b0d4306064ae361802338d86d088e3615420a749ec6c30045b1b0aed1ac6c59044b1b17691cc6c3674531b08a918c6c9034431b0ba11f46c58645d1b1f411b46c5d244d1b094d1d46c5ec4551b17251946c2ffc451b09ff1e46c7c14591b090d1a46cd994491b0bcf1c46c8834511b1ee51846c2b4c411b08c51f86c7f0c5e1b09a31b86c7c344e1b0a4f1d86c34bc561b0a751986c78e4461b17111e86cf8345a1b0bb11a86c36c44a1b09d11c86c2cc4521b09311886c9104421b248104b84f8363ce62e0d93528d8363c66260d85988e8363e162a0d8b458c83611720cf89106c5c94781b1fa51606c7894681b16b9063c490361532380d8b928a03615da300d8b4288036130a3ff584328bfd6103237f586e189fd615a63bf5849e8afd61b3a33f58f8a8337247eb0c011efac7ec45beb17251afac7b8c4beb37d51cfacf3e453eb178d18facded443eb0bcd1f7ac30b45deb082d1b7ac20244deb0deb1d7ac2fac55eb17eb197ac206c45eb17ab1e7ac21ac59eb0a6b1a7ac25ac49eb089b1c7ac301c51eb0c87187ac7d1c41eb0c6b1fbac5fec5eeb1e471bbac5a4c4eeb3c751dbac290456eb257519bac326446eb08991ebac21945aeb0bc11abaccd2415a5257586008e5d62e4a297585ff8c5d61742217584608f9d63e322e758ba48d9d6100a26758b428e9d6130a2a7585e78c9d613fe227584868d99278eb1725163ac2ffc68eb3d39123ac326470eb0805143ac5a1460eb0985103ac2f3c7f6b09ff17dac5d2463c937b5860089ed63f623bb58b928aed67d6a) (ReplayFast.packedGroup 6 0xad89819ca24c2dc520338bd58211a7fa7080117e9c33b46fa71f3d13e9c2af477a7086115e9c598467a70a1d11e9c2c047ba7162b16e9c2acc196535d38b1e836724ba71f070f414e74e2c06169294e9c2c1c130531d38b498874e1b3a3ed385238bb4e14d617fa9b69c30044da70aed1d69c7b2455a72c531969c2a6c45a70a6b1e69c7c1c13052cd384c18d34e4ca609349269c200471a717b11469c79d461a730931069c59447ea71e5117a9c2a446ea70b0113a9c7f8412e13b539d298300256a736290b494cd4e100223538bd88f54e15c22d538b70831426aa70c530b494954e3f6239538b928a54e3dc6315384228854e188a1ee49f29c20b45ca709831b29c5cd44ca7396d0b834e94e15322a53864c8c94e2e5220529129c7a0c78a708030b494b14e180234538b928914e15da385384e48a14e17ae30538f9c87c6240a71f6905204fe4e3d86085297c9c2a646f2724430f8c49e4e2e4a3b938f718ae4e1bd63393840d88e4e2f563d9384b58b64e19f635938f238964e2eda39938fe985a4a53270cab18c9c22cc2c952193841487fa27d270a131749c274c6d2717450bd249a4e11860c629d49c34a414812a938b718ca4e2d1622938f458f24e3c662c9386998d24e2e5624938f558e24e2cc628938f698d84261271e751049c22442ca13f1384008bc4e19da3713859989c4e18163b1386158ac4e160233138ff488c4e14520a1c9e89c785414392d138bd88d44e19da251385a48e44e174a291384b88c44e3ee6211384798f84e3c662e138b998d84e2e56261386158e84e2cc62a138f318c84e2c4622138ba182872782716331609cd69468271e331209c7b4c7027172b0b314a04e2e660c729809c200440271e751ff1c26f45fc731e31bf1c7fcc4fc70c0b1df1c582c57c71e3319f1c5ccc47c70ab31ef1c58cc5bc70c731af1c792c4bc70b011cf1c594453c70a210faa4c78e137a17e890f1c24942e493ee38f718bb8e108e36e38ba38d80a4dc71f6d1d71c5eac19f52ae386008cb8e174222e38bb08f38e2e822ce386608d38e3e8224e394718e38e2e9225629471c5c9461c71ee31071c90647ec71e8317b1c5db46ec70b0713b1c20b476c717ab15b1c586c66c7084711b1c5d1c7ac7169316b1c2c946ac726fd05694958e17fe39638b7f8a58e16ce31638b3b8858e16de3e63864f8b98e2d7e366385bf8998e3cbe3a6399318a98e515a176c9931c2bb444c71ee31e31c2ffc58c70bcd1a31c20b448c70c4d1c31cd70c50c717691831cf48c40c709ff1fd1cba8c5f470d9d1bd1c37ec4f470bfb1dd1c5fec57471ffb19d1cae04474717ab1ed1c21ac5b470a6b1ad1c59ac4b47175b1cd1c376c53471f4718d1c291c43470b5b1f51cea342d252ea384008da8e2f6226a385ff8ea8e173a2aa386b48ca8e1a5e22a39f118f28e6cca2ca39c518d28e3c6624a38f398cf0a714708011451c33b4614716331051c7c2c7e47168b1791c7f2c6e470b011391c22e476470a1d1591c2cc466471e23067c48c8e10d6179a9e91c7b8c5a47094d1a91c7db44a473bc31c91c33ec52471f231891c5eac424708470b494f88e10022e2386768d88e2dc626238bff8e88e74862a238f988c88e3ce622238f198f08e2c662c238b458d08e3d9624238be58e08e3f96282385808c08e143a202384ca8ff0e1a462fc38b868df0e15f227c384a985cb277871f6d15e1cdd0c19c533c386d888f0e17623dc385988b70e13a22c809ae1c5c944b870aed1ce1c7b8c53870bff18e1c7c1443870a051f61c24145d8709ff1b61c34bc4d870bcf1d61c23a4558716251961cfd0c45870d9d1e61c2fec598717fb1a61c21ac49870a6b1c61c7d1c51870a471861c5a4c418708a305694fd0e2d862f439da1833726e8716fb13a1c29ac2f0d3b438f718ad0e180e3343850388d0e2f563d4384358b50e108e354385c38950e2d263943845187d8a528717b118a1c31cc428708f317214f90e182209709721c25c46c870c1106284990e17220a749d21c2004548717b11921c2ec444870db11e21c274458870bd11a21c5cc4590124438f908290270870c011421c5c9460871ee31021c5a147f07098517c1c21946f071e6513c1c58647707288315c1c36ec67070bbb11c1c5eec7b0717ab16c1c21ac6b07166b12c1c226c73070cfb14c1c301c63070c8710c1c7eac7d070bfb1741c311c6d07091b1341c231c7507176d1541c7db46507082d1141c5a4c79070ad31641c90346907088d1241c2904710709910f244a20e180230838f718820e571a3f0391018bc0e2f56370386b589c0e3dd63b03867d8ac0e2eda3303841688c0e18623d0393018b40e148235038fd58940e18d6390384358a40e14d631038f0d8840e3e8e3e0385238b80e4dfa3603856985a4a4c0732031d01c28d454070c350be04c80e17220c749101c300478071ee31601c2eac6807161b1201c7a6c70070a5b1401c211c600717471001c29047ffb26fd17fec2b4c6ffb169313fec20b477fb176d15fec2bec67fb086b11fec2dac7bfb09eb16fec2a1c6bfb0d471cfe497f616620db09cfec30c453fb299518fec7c5443fb17c11f7ec2e445dfb1e111b7ec7a64187126fd85c88ebf63c922afd8646829d265fb0c01117ec7b8c79fb2419167ecb06469fb1e83127ec5db471fb2b8d147ec2c1c61fb1707107ec7c1c7efb082d17bec5eac6efb086b13bec29ac76fb0bab15bec37ec66fb084711bec5d1c7afb0a0716bec2a1c6afb0a9b12bec290472fb240d0b494a5f61802317d8fd8885f62e4a3e7d85768b9f63dc6367d85ff899f66e3a3a7d84228a9f6188a327d8522889f61a4e3c7d868b8b1f62e2e347d8657891f610de387d8bb78a1f619de307d8bb8881f61a263fbd9b248bef6483237bd960c89ef64cba3bbd85e68aef67a7a33bd840288ef62d0a3dbd84c28b6f6169e35bd8f77896f62e9239bd85268a6f6467a31bd985e886f63d063ebd979e8baf6160e36bd8b8389af6571a3abd8bd58aaf610d632bd85d588af61bf63cbd85038b2f6150e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x295b85ea82ad262b70aed10adc33ec7cb716fb172dc5eac6cb70a6b132dc37ec74b71787152dc367464b70cc305714896e16023c5b8f19858ca58b70cad1fa04d16e16721724922dc5c9470b70b3904c14a16e2f62305b8f3a8816e2ca23f9b8f288be6e15223e429bcdc78cc1095279b8f7a82a327737080115cdc7f2c67370c2b11cdc58ac7b371e3316cdc5ccc6b370ab312cdc79cc73370cb314cdc36c463370b0110cdc20847d371e3114a14ba6e2e4a369b85018c86a4d37172b1d4dc32ac55371e33194dc22cc45371fcb1e4dc282c5fd52c9b8fd88d26e2e4a249b85838e26e110e289b8bd58c26e2cd6209b86f58fc6e108e2f1b8fed8dc6e3df6271b8fb68ec6e11da2b1b91b98cc6e145a231b9fa08f46e2c922a1a968dc9d0c3e0d351b8bd58946e2cd6391b86f58a46e108e311b8fed8846e3df63e1b8b498b86e3eda361b84768986e19a63a1b91b98a86e16721ee4990dc2ce43d05221b85768f06e3dc62c1b86718d06e15c6241b84518e06e1586281b8b618c74a603716c306ce4806e2e2216509ff5c34f41b392feb86768dfae3fd227eb8bf48efae10522beb86348287267d7172511f5c2bb47bd71ee316f5c2ce46bd73e5312f5cb3ac73d70d9d14f5c280c63d71e8310f5c2c1c7dd708871775c5eac6dd7166b1375c296c75d708471575c7bec65d70c391175c5a4c79d70cd30fb64b3ae162a34eb84c1893ae4ca60b349c75c200451d70b331875c302c41d70c2b1fb5cd9ac5ed73cb31bb5c7fa44ed717e91db5c7f245cd52b6b84008cdae3ee6236b84798f5ae44d62d6b9fd58d5ae3c66256b8b998e5ae117a296b8fe48c5ae3fe6216b85998f9ae2fd22e6b8f3482c026cd70ced1335c302c74d70c2b1535cf2cc64d72193050e489ae19da3c6b84798b1ae7f56346b8b99891ae1052386b86158287250d717b11835c352440d70b4904b84feae3ee62fab84798deae3c6627ab8b998eeae3fe62bab86158ceae79661fe891d5ceb8c108d3dab8bd58b6ae108e35ab8f0185a4a4b5717110bec4e6ae160e290a94d5ca72c3dc531ab8b01886ae2d263eab84238baae69e636ab8bd589aae2d5a3aab867d87db255571fff1955c8ecc17bd22ab8eff8f2ae137a0d5e9655c5c94695708271255c23146c1538ab848187a0a515735b30fdf4c2ae3f6220ab8b928fcae155a2f2b86928dcae7bd2272b861c8ecae172208089595c244416b1332b840088cae14c237729e95c2ab45a5716031a95c956459b1252b8b928e4ae7f16292b859c8852a62570a6b1095c5e1c19c53e2b85928fb8a5c570c011b15c2bb44c57082d1d15c260c54570b071915c5c1c445717ab1e15c21ac58570dfb1a15c33ac485716bb1c15c351c505727cb1815c367440570ce91fe5c29045f9716c11be5c2f04116927cb8b928ef2e15da2bcb8fc88cf2e115223cb8fae8f72e11ba2dcb85948d72e10a625cb845a8e72e138a0d1094e5c7db4639708ed10e5c5ab47d970aad1765c20b46d9734f30b4949b2e17fe3acb8bff8ab2e3ffe32cb843988b2e16963ccb84ba8794259970a6b1a65c5fac499716fb12c04e32e3dc628cb85838c32e3e0e20cb84438fd2e41022f4b8bd58dd2e14d6274b8b358ed2e3dce2b4b84238cd2e2f0e234b8f7d8f52e15c62d4b86718d52e3eda254b84768e52e16a6390a94a5c330c6297328b04414852e79a63e4b85358b92e2f0e364b85718992e13063a4b8fd88a92e3dc6324b8b838892e110e3c4b92458b12e10d6344b8b358912e2f26384b84ed8a12e3df6304b86e28812e151208ec9fc5c7ec45f1717251bc5c7b8c4f1717391dc5cf34c57170a6b19c5c5e1c47170ae31ec5c260c5b170b071ac5c221c4b17248b1cc5c5eac5317166b18c5c5b14431717931f45c37ac5d1708471b45c7bec4d1708091d45c5a4c55171ead0fb64ca2e15da228b8bfd8f22e2f0e2c8b86ce8d22e147a0ce29245c5c9471171ee31445c2c1c61171f071045c221c7e1717ab1785c29ac6e17166b1385c211c761717871585c7f6c66171efb1185c2b8c7a171ee51685c7db46a1708ed1285c334c72170b930b494a42e501617249885c7c1c421720811f05c29ac5c1717871ef94d82e1802260b8fd88e82e2e4a2a0b85ff8c82e3dc2220b86f08f02e2ece2c0b84138d02e2e72240b84c18e02e7f660b589405c5ce41305300b8fd88802e2e4a3ff38f718bfce17fe37f38f6689fce3d7e3bf38bc78afce11da33f38b9c88fce74e61efa9ef9c2bb45be71ee31af9c210c4be70ae30eff4e7ce15da29f38f718c7ce1bfa088290f9c5eac1b0d3ef38b928bbce3dc636f3867d89bce13f63af38bd58abce12d632f3842388bce10763cf38b498b3ce3d8a1ee49a79c7ec449e708471c79c791c51e717ab1879c25ac41e70cfb1fb9c206c44e52f738616820226ee71fa1058049dce2c923b7386698adce7e823373851685a4a46e71fb11eb9c7b8c5ae71f931ab9c2a244ae716931cb9c7ab47e81297385018367262e717b110b9c5f247ce717991739cc9cc18b1367392a9899ce3fb63a738b358a9ce110e09829939cdecc2d31227384048f1ce185a08ec9639c211c68e717ab0583491ce179238738be48a1ce104e307386ac881ce13063fb38bcd8bece10d617069bd9c7f147c8527b386078eece137a085e95d9c37dc676709bd06f748ece3ffe3db38bfb8b6ce137a179e9ad9c203c4b6709bd0fcf4e6ce2dee29b384de85aba6367086b058d486ce11da3eb3857d8bace10d636b38b5d85cd24d6716931d59c206c5567096b0f234cace14d625d29159c29ac16753cb386768b2ce117a34b38b5e82872496708011c59c5ec4516716e31859c7ffc41671fcb1f99c30ac5e671e331b99c5ccc4e67178b1d99c2b2c566709ab1999cc0cc466708cd1e99c2b345a67080f1a99c7fd44a670c0d1c99c26f4526716bd1899c25041a2921338f1987f2a7c670ced1719c7cf46c670abd050e498ce2f623a338b718a8ce2f4a323385a2888ce2e8a3c3384b88b0ce142634338648890ce14a6383386288a0ce1b32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90510cbc5eac7d2f0bdf174bc28bc6d2f0ccf134bc2c1c752f0d87154bc338c652f221b114bc28f43d053c97944b8beea592f2e9b06ce4d25e2e4a249786728e25e2eca20da944bc7ffc612f173d104bcb49c7e2f2d17178bc5fdc6e2f1749198b49c5e15da3b178f3e8ac5e2f7a0d9c998bc7ffc462f32a71e8bcb05c17bd2d178b928d45e510225178f9c8e45e1bf629178bfd8c45e2f56211785358f85e1bb62e17867d8d85e2fd6261785238e85e60f62a178fb68c85e11da221791b98f05e70f61ee4960bc5c94682f1fff120bc37a4702f0939140bceb9c602f0d65100bc33947fcf307b17f3c37ac6fcf164d13f3c5eac77cf175b15f3c2c1c67cf2de711f3cba9c2ebd3de78b0185a0a5bcf0aed1af3c7ffc4bcf283b1cf3c2ec453cf0ad118f3c5a0c43cf17dd1f73c8dec5dcf0b5d1b73c25744dcf0d791a1d4eb9e2e4a2ae78f718cb9e3ffe22e79cdd8f39e68b62ce797538d39e2ebe24e79e1d8e39e131e28e79eb38c39e3f4a20e78f628fd9e2d8a2f6795b38dd9e195a276784568ed9e4d663f4095b3c7db466cf3ef311b3c780c2d053d678b928b59e78ce35678fb68959e15f6396784fd8a59e10d6316784b58859e2f363e67841d8b99e3dca366785768999e2d063a678bee8a99e46f6326785ae8899e1bb209589e33c5c9458cf0aed1a33c7ffc48cf0cad1c33ce69c50cf16831833c5f7440cf237b1fd3c2d745f4f095d1bd3c87ec4f4f0a2d1dd3cfd04574f0deb19d3c2134474f17ab1ed3ce51c5b4f0ddb1ad3c28bc4b4f0a250f724e69e2d0629a785768c69e2fba21a791bd8fa9e16ba2afa9753c240c2d0536a78bd5837aa4d4f0aed1d53c5f74554f083d0fda4ca9e2e4a22a785768f29e3cfa2ca78bde8d29e1b3a24a786fd8e29e2ff628a78bd58c29e14d620a786ed8fc9e19f62f278bf58dc9e148e2727983d8ec9e3eda2b2784768cc9e46e623279c3d8a86a7a4f17331f894b49e2e4a352785768949e3ffe39278bb28a49e3eca31278f328849e678e3e2785ef8b89e19fa36278f3e8989e2f7a3a278f428a89e2fee322786ce8889e199e3c27849c8b09e1bf634278bfd8909e2e9238278bd58a09e14d63027867d8809e2fd63fc785238bf1e3eda37c7847689f1e668e3bc78baf8af1e5076243a99e3c5c94478f1fff1ee3c5e8c5b8f20c71ae3c5fdc4b8f28811ce3c3214538f168518e3c37ec438f17fb1f63c28bc5d8f0ccf1b63c5d244d8f164d1d63c5eac558f0a6b1963c33ec458f17eb1e63c291c598f1f6d1a63c23b4498f0d2d1c63c2f34518f33471863caf6c2ebd20c785768fd1e1bd22f47849c8dd1e7a8e27478bee8ed1e7376168295a3cf0ec2ebd33479b9d87b8a468f0c29050e4f51e15da2d4791bd8d51e16ba254784ae8be1a728f1fff14a3c7e44628f1e7510a3cf0ec7c8f098f1723c32b46c8f3f411323c37ac748f17ab1523c23ac648f0b9b1123c5d64788f17e11623c2c44688f1e511223c5904708f0c731423cc04c608f17331023c59a47f0f0a691f894be1e3dc637878fff89e1e2e923b878b268ae1e710e3387858388e1e2e0e3d8784438b61e2f56358784358961e2cd6398786f58a61e12b6318784238861e3eb63e878f7d8ba1e3eda3687847689a1e650e3a878b498aa1e155a34869943c7ffc450f0a2d1e43cfd04590f16ad1a43cc41c490f283b0baf4e21e3dc628878fff8c21e2d062087937d8fc1e2c262f0790fd8dc1e145a270793038ec1e2f562b078bad8cc1e19f623078fb68f41e62762d078bf58d41e14d6250786ad8e41e620e2907941d8ef6a620f1fff1083c2ec47c0f243b1703c2b446c0f2a3b06674981e2e4a3a078fff8a81e1bd63207843d8881e2cf63c078f438b01e7e8234078f7a8901e120638078baf8a01e5076300786d88801e48763ffb8b188bfee199e37fb865689fee3d1a3bfb844282e8a57f72323057d4cfee2f6223fb95b58f7ee71d62dfb84b88d7ee2e6625fb84e88e7ee168a29fb86088c7ee15e60b0890fdc23b47df70853177dc2bec6df7086b06a349bee3ffe3afb9ded8abee3f6232fb8f7188bee3ffe3cfb9e1d8b3ee131e34fb8f01893ee2d2638fb84238a3ee3c8e30fb8bd5883ee12d63f7b85cd8bdee19f6377b840d89dee2eb23b7b8fb68adee11da337b86448b16a46f70aed1ebdc7bf45af70d9d1abdc241c4af717ab06fd4e5ee3dc6297b8fff8c5ee2f3e217b97dd8f9ee6f022e7b86fd8d9ee2ff6267b8bd58e9ee14d62a7b867d8c9ee2fd6227b85238f1ee60f62c7b8fb68d1ee11da247b989d8c2ea70f71fb1143dc9dcc3dc5307b8b92881ee3e923fbb84648fd025f772dbb1bddc5c944f771f491dddc232457770ce519ddcfd0447770deb1eddc5eac53a52dbb8b928d6ee41b625bb8bb28ecea73770b0714ddc221c637717ab10ddc59ac7d770deb175dc211c6d771efb135dc7db4757708ed155dcc4ec517532bb8f3988aee2ee63cbb8f198b2ee156634bb8b55892ee155638bb98198798a51771ee3185dc22b42d2520bb842a829027e770931179dc2cc44d01373b8b5689cee155a2b729d9dce8ec56770983199dc2c1c467708871e9dc5eac5a77166b1a9dc37ac4a771efb1c9dc7db4527708ed189dc28b458b5213b86008f8ee3f222e3b85888d8ee2d82263b8f6083372747729db04c14a8ee2e4a323b8442888ee2d7209789e1dcadac58772b5b1c754d0ee199e243b86268e0ee2fa20bb0941dc79cc60770d73101dc78cc7fb7173317edc58cc6fb71f7313edc31cc49a53bdb848185d7a57b7366519edc7cc447b709231eedc2a545bb70db11aedc5c344bb71e731cedc78cc3d9529db8f718c76e160e21db84438fb6e2f562edb8b358db6e108e26db8f7d8eb6e2d262adb845687db265b709610bcf48b6e3d323cdb86008b36e3f2234db861c8936e3fb238db855085e4251b71711061c4c36e3ffe3d5a906dc5c947eb71ee317adc916c6eb70b0713adc221c76b72c9b1a8d4ad6e5026285a99adc32f446b71ebd050e4f56e2ca22d5b84398d56e3c66255b84a58e56e1a96) (ReplayFast.packedGroup 6 0x17ab138fc29ac763f0ddb158fc7dec663f0cfb118fc2c1c7a3f0947168fc5fac6a3f0a47128fcd07c723f1ee5148fc878c623f3f41108fca87c7c3f1fad170fc334c6c3f08530b494987e74863a1f8698836c2543f1ee3190fc5db4443f3d8f19b94f07e11662c1f850585fa2683f1fb1120fc7b8c703f392f140fc5c94603f1fff100fc8cbc7fdf0ac517f7c27146fdf0ccf13f7cfd0477df243b15f7c5ab4490d33ef8bd888fbe2e4a3def8b718b7be3dc635ef8fff897be2f4639ef8ba48a7be579e31ef8f22887be425e3eef99478bbbe515e36ef8bfb89bbe60de3aef91378abbe2f3e32ef915788bbe2ebe3cef85568b3be2d5a34ef8b49893be3c8e38ef84b58a3be103630ef9fa0883be18123f6f8b628bdbe198a376f84c789dbe199e3b6f95b58adbe71d6336f8be488dbe12e23d6f8b998b5be3fd2356f8485895be1a16396f85c58a5be1356316f8505885be60663e6f84598b9be2f4a366f8655899be184a3a6f98b98a9be3cc6326f84c98284a44df37811e37c37ec58df17fb1a37c5eac48df0a6b1c37c2c1c50df0a4711974c1be3f62206f8fff8febe775e2faf8bcf8debe6f0227af94d7837ea775f1fb115d7c7b8c675f1fff11d7c8abc7b5f175f16d7cbabc6b5f3de712d7c5a4c735f084714d7c5eac635f1f7b10d7c33ec7d5f312f0bb64babe2e0e36af844389abe10d63aaf8b358aabe11f632af8f7d8d4ba455f17251e57c7ffc595f3c3b1a57ca0ec495f098f1c57c2314687528af94408c2be1bf620af8bfd8fcbe2f562f2f85358dcbe3ef6272f867d8ecbe160e2b2f85238ccbe6a5e232f8f718f4be2d262d2f8fa985a0a6a5f1fb11297c7b8c725f176d1497c7e4c625f0a890496484be2e4a3e2f8f718b8be3ffe362f8f1c898be12723a2f84c78a8be2fee322f8f62888be2d8a3c2f94408b0be1bf6342f8bfd890be2f56382f85358a0be3ef6302f867d880be2fd63fcf85238bf3e7e8237cf8b4989f3e3d5a3bcf849685db2579f172519e7c7b8c479f1fff1ee7cd73c5b9f093918e74d73e2e4a25cf8f718e73e3ffe29cf96678c73e2fee21cf94408fb3e1bf62ecf8bfd8db3e2f5626cf85358eb3e1bb62acf85238cb3e3dca22cf99478d502799f30330b314b33e651e2f4e9a67c33b4499f172b1c67c32ac519f1e331867c22cc419f1fcb1fa7c282c64d52f4f8b928dd3e3dc6274f8fff8ed3e529e2b4f8bcf8cd3e6f02234f86fd8f53e2ff62d4f8bd58d53e14d6254f86ed8e53e148e2d4094a7c2004629f1fff10a7c813c7c9f175f1727c79d46c9f283b1327c2ec4749f0db11527c2744649f0bd11127cc04c789f16211627c2c04689f26811227c58cc709f0a911427c78cc609f08730b284813e12063f8f8f718be3e4f1e378f989885a4a4f1f17251dc7c5a0c571f088719c7c59ac471f1fdb17504f63e1a4a172496c7c33b46b1f16e312c7c7fcc731f0a0b14c7c78cc631f08b310c7c7f2c7d1f16ab1747c32ac6d1f0a1d1347cc0cc751f0a131547c250c3cc5328f8b9288a3e3ffe3c8f8f498b23e55ee348f8b418923e160e388f8b838a23e110e308f8bd58823e10d63f0f8b358bc3e1bd6370f86fd89c3e14363b0f86a38ac3e3fb6330f8f7d88c3e6f023d0f94408b43e2f3e350f8bfb8943e1272390f96fb8a43e3dca310f8ba48843e2e4a3e0f922b8b83e3f62360f85768983e3f5a3a0f8b248a83e632a320f9fa08883e1b3a3c0f856e8b03e3e5a340f84008903e3ffe380f8baf8a03e3cea300f941d8803e17623ff786d88bfde15a237f785e889fde2d123bf798098afde2fc233f78b1088fde3ca23df794098fc4a5bef17251afbc7b8c4bef1fff1cfbc7b1453ef1f9318fbc271443ef098f1f7bc5db45def3f411b7bcadac4def16ad1d7bca1ac568d2af78b928cbde15da22f78b718f3de3ffe2cf78bee8d3de7bae24f78bfb8e3de127228f79c5b8c3de4cee20f78f228fdde3d8a2f7785628ddde131e277786678edde56d62b779c758cdde2f92237794358f5de2e662d778ff48d5de1716257784d58e5de1416297798198c5de1426217784598f9de2f4a2e7786558d9de3ca61662933bc2bb474ef1fff153bcdadc64ef179f113bc8dec78ef0b5d163bc257468ef3877123bcc1dc77b538778bb68a1de5df63194983bc28b440ef08011fdbc7ffc5f6f17491bdbca0ec4f6f0bb11ddbc36c4576f243b19dbc2b44476f09d11edbc2f445b6f0ccf1adbcc04c4b6f0d791cdbc5884536f175b18dbc9a04436f17ab1f5bc7a245d6f0deb1fa04dade2e4a26b79bc08eade1bf62ab78bfd8cade2f5622b785358f2de1bb62cb7867d8d2de2fd624b7922b87b92716f1fff145bc7eb4616f3f37105bc79342f3d3f378b928bcde17fe37378fff89cde12aa3b3791bd8acde173a33379e1b88cde3c8a3d378f628b4de158a353784c7894de199e393795b58a4de71d631379435884de2e663e3784858b8de1a16363785c5898de12563a3784d58a8de3ffa32379819888de62e617a49e1bc5c94586f31951a1bc351c486f0b471c1bc21ac506f166b181bc2f6c406f17071febc216c5faf1ee51bebc5d244faf1f2d1debc7ffc57af175f19ebcd99c47af3c3b04c74f75e2e4a2dd78fff8d75e510225d7857e8e75e1afa29d786fd8c75e2ff621d78bcf8fb5e2f562ed785358db5e173626d786ed8eb5e19f62ad786438cb5e128e22d78bf58f35e4eae2cd78f1c8d35e131e24d78f628e35e3dca28d784928c35e1bb220d79fa08fd5e12b22f5785168dd5e1252299493abc5c9476af1ee315abcb55c66af1f9311abc27147aaf2c5b0bb64b55e3f6235578b928955e3ffe39578f728a55e2e9231579a2b8855e2c923e579fa08b95e181236578f968995e2ebe3a57941d8a95e144a325785d88895e1b623c5785178b15e17a23f3a9a2bc5c9448af176d1c2bc28b450af09251fa04c15e3ffe20579cbd8fe5e12aa2f979e4b8de5e100a279799cb8ee5e5a2e2b97858285fda672f0aed11cbc7ffc7b2f349716cbc836c6b2f307b12cbc37ac732f1f0514cbc2814632f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc093410c782490430a093810d2f04a04309293010c333c80430bb93fe0c790cbf830ae337e0c361c9f8317873be0c5eacaf830a6b33e0c37ac8f8317db3de0cc1ecb7833f4135e0c24943dc94bc18b929cf0615da53c184c298f06fd8243c18f8c9f7062ed25dc186ce9b7061bf64dc18bfd9d7062f5655c1853599706173645c186ed9e7062fd659c18f2c9a70660f649c18b6c87b92e383093d06ce547062e461692b0e0c31cc838308f312695fb0615da5ec1844d9bb0615364ec18b4d9db062f5656c1853599b062cd646c186fd9eb063e0e5ac18fc39ab061b3a4ac186719cb06147a0c82a960c5ec4c5831fff2160c37a4f9837f812e60c5e34d98330572660c59d4e9830af52a60c5dd4c983179f2260c5d7cf18344412c60d9104d1836e412460c5ccce1830c732860c23ccc1831e512060c5944fe8324d32fa0ca16cde830a9127a0c58ccee831f332ba0c25c4ce831e3323a0c22ccf6831e092da0c2824d6831fe125a0c2424e68309f329a0c7fccc6830c8b21a0c212cfa830acb2ea0c222cda830ccb26a0c5fa4ea831fe92aa0d2504ca830ced22a0c5bb4f28316952ca0c59a4d2834c410f145250619da7141850e945062cba61418f2e9050616aa7e41854a979062dea160cb720c20049c830ced3b20c2cccac830c0b3320c292c8c8317e93d20c7fa4b48362413520c287494833f133920c7974a483092105aa58906100242418b4a9f1063cd25c4185aa9b1061a820b00a620c2d54e8830cb92a20c37d41b71644199ad833b288831fcb3c20c30acb083162b3420c78cc908317333820c2acca08308733020c23cc80830cb312695fe062e4a5f818fff9be06b9024f8185ef9de06940257818f3299e0612ca478186b29ee0697025b818b9e9ae0684022aaaa5c0c5c94e7031fff29c0d0a04c703179f21c0d8604fb0316752ec0c5dd4db03175f26c0cedfceb032eff2ac0cf0eccb03173322c0c263cf30309ab2cc0cabfcd30308c524c0cc0cce3030ccf28c0c2d0c3cc561818fff9060660ae7e8199f797a066d7e6e818baf93a06715676818f7195a06160e6681844391a065d5e7a818bd596a062cd66a81855692a061bd67281842394a063df6628196fb85a4a85030af53e40c793460ad5c818fff9b2069a024c81b2409d2062f3e5481847e91802c9030ced2240c7ffcf10366012c40c59d4d10317752440c5d7ce1032eff2840c5cccc1030c732040c23ccfe0324d32f80c58ccde030cb32780c78ccee030ab32b80c7fccce03084b2380c58acf6031fe92d80c7d54d60308d52580c5a54e6031e5d050e54c0610026301867690c0618d27d01843497406143a6d01851482c029a030ced3a80c7ffcaa03173d3280d18048a031ebd3c80c32f4b2030a1d3480c7f2c92030c2b3880c58aca2031e333080c5ccc82030ab33f00c21ccbc0308f33700c32cc9c0324d33b00c5d7cac0317753300c253460ad46018fff9e8062f3e5a01857a9a806169a2fbaa500c5e8ce4035c012900c5cf4c40323b32100c2bd4f8031e4d17dd570062f626c018fff9300668b6740199bf950062cea6401857a910062eea78018bcf960062ebe68019e1d9200676fe7001977f940062e66600186399000611e63fff84d58bffe55fe37ff8f2889ffe2ca23bff92698affe606633ff854888ffe2c663dff8f318b7fe12e235ff8f19897fe128639ff85a18a7fe3fc231ff84f9887fe3fe63eff8f1487fa25dff0a4b1b7fc7d544dff16951d7fc7a547e252aff8bd88cbfe2dc622ff86398f3fe11e62cff85c58d3fe135624ff8f288e3fe2ca228ff98198c3fe142620ff85488fdfe2cc62f7f8f298ddfe12e2277f8f0485e9276ff172b15bfc80ec1155337f982b88dfe5afe297e9ebfc264c10b12d7f8fff8d5fe3e5a257f8baf8e5fe6d7e20b694bfc7ffc62ff20b710bfc5c947cff1fff173fc25546cff3abf133fcdafc74ff175f153fcd1fc64ff2e5f113fc219478ff215f163fcdefc3dc5347f8b92891fe3dc6387f91dd8a1fe60f6307f96df881fe10ca3fbf92df8befe2f5637bf8f9d89efe1b763bbf84238aefe2e8e33bf8fea88efe2d263dbf8b0188b025b7f39bf1adfc5eac4b7f0b071c554e6fe2e4a29bf8f718c6fe108e21bf8b498fafe2c062ebf95c787a0a6d7f2e4f040049afe509e16329d5fccf7c557f23f3195fcbcfc457f23bb1e5fcc1ec597f17251a5fc260c497f0b071c5fc221c517f17ab185fc59ac417f0deb1f9fc7f6c496d2f3f8b928dcfe15da273f8f718ecfe3ffe2b3f8fb28ccfe63be233f8bb68f4fe2ebe2d3f85e68d4fe145a253f85c98e4fe1306293f85838c4fe2e0e213f8bd58f8fe10d62e3f86f58d8fe3e76263f86dd8e8fe1bf62a3f86758c8fe2f36223f85038f0fe7e822c3f8fea8d0fe3d12243f84868e0fe67f6283f9b328c0fe131e203f86678ff7e77be2fdf86ce8df7e155227df909d85d6277bf0c5515efc300c3f6933df8b9288f7e5cbe3ddf8fb28b77e3ffe35df98ef8977e2ebe39df946f8a77e145a20de98efc200443bf17251f6fc7ffc5dbf283b1b6fc2ec44dbf0db11d6fc90ec55bf09d1196fc2f4445bf0ccf1e6fcc04c59bf08851a6fc588449bf0a2f1c6fc24c44d0128df98af8c37e46be3f40906fc5db47ebf387717afc33ec6ebf237b13afc5eac76bf1f3b15afc36ec66bf1fd5135348d7e12063d5f8b418b57e160e355f8bd58957e3e76395f86dd8a57e3faa320298afc37ac42bf17ab1f2fc2c1c5d4d2e5f8b928d97e15da265f8fff8e97e4d3e2a5f84a48c97e1aca225f85368f17e60f62c5f8b368d17e1bd6245f85f58e17e2fd6285f8ff58c17e2f56205f84358fe7e14d62f9f8b358de7e2eb6279f85838ee7e17762b9f8bfd8ce7e1976239f9bc08f67e51022d9f938b8d67e3faa259f8bcf8e67e2fee299f849c8c67e5bce219f8baf8fa7e4d4e2e9f9ef38da7e52da0d9c934fc5c94753f1ee3154fc7ffc653f33ef114fc2f7c793f08fd164fc33f4693f2717124fc2d8c713f179f144fc5fdc613f0dfb104fc5fec7e3f0939178fc5d246e3f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b3ee8c226cbba30b9b36e8c2c1c9ba31f193ae8c2a64aba3098332e8c7c848ba308f52a285e7467c6659d186159a746888249d18b999c74611e6286aa8e8c3004c3a31fb120e8c7ffcfda356d12f68c7b84dda30de12768c7a9ceda30cf5183955b463dc666d1ad6891b4619ea7ad198ed8a42ab5a30c013568c2bb495a31ee33968c7ffca5a31f5f3168c2b7c85a309df3e68c5a9cb9a309973668c365c99a31f373a68c26bca9a30bef3268c333c89a320db3c68c59d4b1a30af53468c5dd491a3179f3868c5d7ca1a36a513068c5eac81a30bab3fa8c37acbea30dfb37a8c211c9ea317473ba8cfd04aea30d9d33a8c5a4c8ea31ead3da8c780cb6a30c8335a8c2b4c96a3170739a8c7c1ca6a31fc331a8c268c86a31f233ea8c21acbaa30a6b36a8c28bc9aa30bdf3aa8c281caaa30a9b32a8c5d248aa309613ca8c2414b2a3164d34a8c7c6492a30a9938a8c7ea4a2a31f2130a8c290482a316413f28c3304bca358513728c33749ca33e333b28c790caca31fcb3328d11048ca31e333d28c3694b4a3172b06315a94618024a518bb59c9461136525185cd98946160e42518f8c9f14615325c5186419b1463e424c5186009d1463f2254518470991462e82445184ec83562f0a30a0904b85614610026851b948921465526705186d294146114a6051857c901462cc67f91859897e4644b6172ab7c8c5da49f230a033bc8d6e44af231f1933c8c2a6c8f230a6b3dc8c7c1c19055b91852c9ae4619064b918fec9ce46160e53918bd58296ac7230b2934c850e462e4a7d918f71976463dca6d9186ed936463fb675918bd5956462cd66591842391646110e79918b49966463c060c82b4c8dba4493230a6b38c8c2a6ca3231f1930c8c2f64832316d93f48c320cbd233fb304ac5ba463f364e918f839da4612b2569186ec8320acd230cc32348c2b8cf5230d872d48c5eacd5230deb2548c211c90c172918b9294a463ffe6291b57090a463cca7c9186b2972463f4a6c91a7f093246c122749185ef9524619da64918ba4912463e0a78918b26962469e4268919dbf9224682427091846a9424614ba38bab048c7ffc812370a13f88c5fdcbe2349113788c2bb49e231ee33b88dac44ae230ae33388c338c8e2317933d88c328cb6231f2318e95ac4615da4b118f719cc461b0e53118bc398c462f56431185359f4461bd65d1186fd9b446108e4d118ba39d4462df65511b808994461b3a45118b499e4461946591184019a446115a0ad2a488c7ec4e2230ced2888c2bb4c2231ee32088c5874fc230b9d2f08daf84dc235fe12708c361cec230b872b08c5e1ccc2317ab2308c21acf4230a6b2d08c37acd42308472508c276ce4230a072908c5becc42317492108ca0ecf82344412e08d8984d8230a1d2608c5a54e8230b552a08c5854c82370112208c5a4cf02308ad2c08c2db4d0230a892408cef0419b970118b92940463dc660118fc990046138a7fe1962d82db2bfc3174937f0ca0eca2c14fe184259df86149657e18f1999f862e6647e18b199ef863ee65be1943598702d7c31ea525f0ca0ece7c30c0129f0c5c94c7c31ee321f0c7ffcfbc351612ef0c2814dbc3090526f0c361cebc31f872af0c28bccbc30ccf22f0c5eacf3c3166b2cf0c5a8cd3c30ac524f0c3314e3c31f2928f0c37acc3c3163b20f0c59ecfdc308472f70c5a6cddc30a992770c7c64edc33f412b70c5a4ccdc31f212370c7ab4f5c30ab12d70c79541b196ae18b9292b863ffe72e1bf9094b86b9c262e1840290b86130a7ce1b99085fdab9c317253670c7b8c99c31fff3a70c5d24a9c3283b3270dc28489c317f73c70d4584b1c30d873470c5e1c91c31f873870c5eaca1c30a6b3070c59ac81c30bab3fb0c37acbec30dfb37b0c211c9ec317db3bb0c7c1caec3169b33b0cc1ec8ec31ee53db0df184b6c30a9935b0c326496c30bc939b0d0d84a6c3486131b0c234c1905436184009f58618025d6185769b5863ffe4d6186ce9d58611d25561867499586145e456185209e586140a59618b209a586f442496186269c5864bfa0b00a8b0c2bb4c2c31ee320b0c7ffcfcc30ae32f30c338cdcc30ca32730c5a8cecc31f232b30c28bcccc30a052330d8984f4c30d9d2d30c5fecd4c30a6b2530c291ce4c316932930c2b0c687562618fff909862d86343abe30c2bb4b8c30deb3630c256c98c30dfb3a30c781ca8c308473230d8e8488c30d9d3c30dee8490c158618b4d9a1862cd61f86a430c5c94e0c31ee32830c5a4cc0c30cc32030c2b8cff430b872fd0c5e1cdf43086b27d0c29acef430d472bd0c5f6ccf43085323d0ce15c3dc97ba18b9296e863e466ba1867192e862f0e73a1853594e862fb62ea0b1d0c5c9487430aed3ed0c5874bb430ca336d0dfb049b430ce33ad0c2e1cab43178732d0c21ac8b430a6b3cd0c7d6cb3430d4734d0c5f6c93431ee538d0d0a84a3437aa130d0c5ae483430d253f50c7b8cbd431fff3750c5a4c9d43343b3b50c2b0cad4316793350c2b448d430c4d05d85ea8618025aa184749aa863e324aa184609ca86148252a18b2a98a8614060b3ca150c5c94f9431ee32e50c7ffcd9430a052650c2414e9430a2f2a50c333cc94316252250c7894f1433f412c50c5a4cd1430a2d2450c2b0c10a570a185829cc82a1430ce33050c2a8c443540a185358291afe431fff2f90c2f7cde436d212790c33b4ee4317492b90c5934ce4344412390c2874f64316952d90c7d54d643084b2590c80ec14957321a96094c8650d66321847990c862e667d2186159b902ba43082305095b486b2424d2185d29d4863d4a55219435994863ee645218f199e4862e565120ac90cedfcd24341212490cc0cce2431f052890c5d0cc243084d0f31504862d567e2184d5978861b566e218f19938862e66762185599588610e6662185999188619e624d2bd10c5ec4b44317253510c7ffc944316333910c2ccca4431e333110c5ccc844308733e10c322cb84308f33610c7944984316513a10ca16ca84317e13210c2a448843098f3c10c25c4b043) (ReplayFast.packedGroup 6 0x1e832764c30e4ed9308872b64c2e44cd93166b2364c2024f5931efb102556b263cea6ac9a7f092b26b3a272c9b37894b267be662c9916985e1a85930c013e64c7ec4b9930c9b3664c2a6c9993086b3a64c29aca99309eb3264c7d6c899309db3c64c5becb1931f073464c23b49193290b3864c2a24a1930dc53064c79e481931f4104185fd263f625f49854c9bd2611364f49854d9dd262d3657498bd599d2614d647498b359ed261bd65b498b7d9ad263e0e4b498fc39cd263eda5349847698d26521643499ef99f52615125d498f279b52610124d498f1c9d5262d5a5549849f995263cea4549a7f09e526b3a266f0aca4c2e84d29332d3054c5252612c20d5eb8a4c5ffca2931fff30a4d82c4829370f13f24c31fcbc931e7f3724c319c9c930a673b24c295cac9316573324c2edc8c930c6f3d24c247cb4930b3f3524c337c94931f8f3924c78e4a49378f13124c317c849370893e24c3004b8931ee33624c5ffc98936f093a24c7e4ca89317933224d5a24889357893c24c20fcb0930b753424cc404909332d33824c260ca0931f193024c5c1c80931f213fc4c21acbf130a4137c4c5aec9f1317413bc4c3304116957898bff99e263cea4789a7f09ee26b3a25b89a9c49ae262f564b8986c39ce2615c64888a9c4c3004c7130aed21c4c5ffcfb130bab2ec4c37ecdb1366f126c4c35fceb130ae32ac4c2e1ccb13178722c4c7e1cf313086b2cc4c29acd313166b24c4c281ce3131f0728c4c5a6cc3130c8320c4c7c64fd131f212f44c58f4dd130a412744c3674ed130cc1066e55a262ffe6689854c91a262d367a89996996a262cd66a898b3a92a2616ea72898fc394a26107e6289857190a269fc27c89ace892222b9130aed3644c211c99130a473a44c5eaca9130a6b3244c2c1c891317fb3c44cd74c3d05588985028e892d1131e15046a52226cde20d7eb844c5ffca1130ba13044c2a64811332d33f84c23d4be130961062f5bc262ffe4f09bc789dc2618be5709bd8499c26107e470984b096422f6130c012d84c7ec4d6130b752584cc404e61332d32984c260cc6131f192184c2a64fa1317072e84c7c84da13086b2684c2904ea1316bb2a84c23ecca1317412284c3304f21356f1045a564263dc66909865a924263cea7109a7f094426b3a26109a5049042619067e098583978263e0e6e098bd59382614d6760985d5958263e76660984239182615367a09841a968262d266a09adf882a6294131ee33904c5ffca41366f13104c35fc841317493e04ca0ecb81344093604c5a4c98130d533a04d7fc4a8130ce33204d6184153144098bff9e026108e580985239a0262f56480985359c0261b0e500999459802615c640098b619ffc6876209ceaff8c7b8cdfe30d5327f8c338cefe30d872bf8c5eaccfe30bab23f8c7cecf7e308352df8c7b8cd7e317ff25f8c5d24e7e3444129f8d9bc4c7e30d7f21f8d67c4fbe31f192ef8c2a6cdbe3169b26f8c29acebe3166b2af8c7c1ccbe31f8722f8c320cf3e30d530671567c6180269f18f90927c6148271f18ba0947c6198261f1acc8907c63f627ef18b8397bc610d66ef18b5d93bc611f676f18f9a95bc615121e2cb378cf8cca92146f186009ebc662025af199699abc613064af18f8c9cbc6153252f1858398bc62e0e42f18f909f3c62f565cf184359b3c614824cf18f9d9d3c62d7654f18ba0993c6198244f1841a82cd2f1e308f52c78cc404d1e332d32478cc4e4153170f18f71943c63ffe60f1b3b8903c63d4e7f71867a97dc6e8e26f7198ed8260a9ee34fe13bb8c79d4aee30a9506aa59dc6180247718fd89edc63f225b71b2389adc619ea4b7199699cdc679a653718f8c98dc61532437185359f5c640825d718f909b5c63ed64d71846d9d5c62d0e55718bc3995c62ea2457184689e5c61102597186b89a5c611c24971ba389c5c6130651718f71985c63f22417185839f9c62e0e5e7184439b9c62f564e7184359d9c62cd656718f9d999c6108e467186759e9c613b65a718f7d9a9c62d264a7186889c9c61b8a52718fb6989c6155a427185a99f1c63cf25c71841a9b1c619c64c7196758270ae8e3082d2a38c8fcc11d964718b92911c63ffe78718faf961c615be687184ef921c62d4e707184cb941c61b2e60718f9b901c6135e7fb185f797ec641b66fb184c793ec62cea77b1857a95ec62eea67b18f1c91ec62f3e7bb18baf96ec6fb626bb1856292ec6199e73b184b094ec62e9263b1941d90ec6120a243abed8c7ffcbb63174936d8c25849b63283b3ad8d1104ab63729132d8cf8cc8b630bdf3cd8da6c4b36317ab24d85a6c61b0e5160a4d8c7b8ce3631e9b28d8c296cc363084720d8c7a64fd6316932f58dbc44dd631fb12758c33b4ed631ee32b58c2e74cd630a1d2358c5a54f5636cb12d58c354cd5631f532558c338ce5630b872958c5e1cc563086b2158c29acf96308fb2e58c5beca1616cb18fd8932c6190674b1946d952c62e0e64b18443912c661b678b18435962c62cd668b18696922c611f670b18f7d942c6625e0b6cb058c5c94816308c53f98c7b14be6316c53798dbe44ae614f3185d69dcc63d463ee2ab98c5ffcce631fff2398d4744f6630c7f2d98c79fcd6630a672598c595ce6630bb72998c31bcc663091f2198c2cfcfa630cdf2e98c273cda631ee32698c5d24ea6309052a98d44c4ca630a992298c226cf2630a9b2c98c5eacd2630a6b2498c211ce2631f073cc8544c63dc6613185d0904c6e7a27e318600978c63f626e318f71938c62ffe76318641958c6160e66318b83918c63e0e7a318bd5968c610d66a318535928c61756723186f5948c62c3662318423908c62f367c31854d970c662726c318404930c62d2674318f8c950c618be643185d6910c63e4278319f71960c6148268318fe1920c63e4670318ba0940c61afe603186ac900c63db27fd18b2697f463c926fd18b1893f461b6277d18f3995f462ee667d18f1991f4615667bd18fe596f462d566bd1855592f467c663cceb9e8cf6aca7a30c0131e8c7e4487a3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78d98fc896366193268d99a9e92366118270d9847094366114260d9859e9036616a64958bfacc2bb4beb3615937acc58749eb37ec13bacc328caeb30ce333acc361c8eb317873dacc5eacb6b30a6b35acc7c1c96b30dfb39acc211ca6b36fe931acd356486b331b305c35f5662ffe5d598f1c9b566df221f8ea6acc3004eab317252aacc7b8ccab3176922acc3264f2b308c12cacc320cd2b3080324acc5a4ce2b31ec528acc2b142f51615986009056615da7e59b62c979661b0e6e598fc3939662f5676598b3595966175666598f4d9196614b67a5986fd969662d366a5986ce92966165272598454949663d32625985209096693527c5986009716618324aa8b62cc2bb498b31ee33a2cc2b8ca8b30ce3322cc5e4c88b31f5d3c2cc3674b0b30dfb342cc5fec90b317ab382cc29aca0b30b07302cc291c80b316933fccc354c19055f9986ce9be667b760dfaa7ccc2bb4ef331ee32bccd8b24cf330ae323ccc338cf73317932dccc28f4d73317232f0c52e6615da73998fae94e6613066399968d82b8a873331393eccdf5a44c215d9985d09b6662ffe4d99bf849d6662ffe559998809966665a64599864c9e66612c25999a1b48317ad3330c0124ccc7ec4e3330aed28ccc7ffcc3336f1920ccdf064fd331ee12f4cc2784dd330de1274cc2f84ed331ea72b4cc2b9ccd331f01234cc5a04f5330b712d4cc33d4d53332d3254cdd1c4e5333cd3294cd3864c5330a6b214cc7dacf93317fb2e4cdc2641b396c998f1c93266df220826ba4cc2c1ca9330aad18915926619da4499ace89e2669fc258998f3a9a266143a48999f199a222e1337f19284cccfac154d60999c658260a813317d105dc5fc663f225f1984aa96462de330c01278cc7ec4ee330aed2b8cc7ffcce331f91238cc7d44f6330cd12d8cc365cd63316d7258cc2204e6331e81298cc35c4c6330cf5218cccb4cfa3374712e8ccf34cda330a6b268cc7dacea33097b2a8cc5fecca334e19228cc3674f23349192c8cc2384d2331769064c5246615da71198f71944662f2a611984c6904663d467e19851e978662d266e19963987a0a9c330b293b0cc7ca4ac330dc5330cc260c8c332fb304ed5e86615da5a1985d09a86612c24a19864c9c8663d2e521986ea9886613aa4219846e8ffaaf8331fff2e0cdd3a4d8331f5f260cc2b7ce83309df2a0cc377cc83316a7220cc265cf0331f372c0cc26bcd0330bef240cc836ce0330af5280cc5dd4c033179f200cc5d7cffd36be92ff4c2584d3d16fe9857693fa63dc677e9857195fa619c667e98bc991fa63eba7be98b4996fa62e460d9cb5f4c5c9497d30aed39f4c7b8ca7d31fff31f4c78e487d3098f3ef4dbe44bbd31ec536f4c2ca49bd30d9d3af4c37ecabd317fb32f4c5eac8bd30a6b3cf4c2c1cb3d30a473cc85a7a63f6249e98f719c7a63ffe51e9b2a4987a617be41e9b7889fba6bfc25ee985949bba63e524ee986c39dba6170e56e98bc399ba62f5646e984359eba614d65ae986f59aba6108e4ae984ed9cba62df652e98f8398ba6e02242e986419f3a61b8a5ce98b499b3a615124ce98fa982db2e9d30cf52a74dd1c4c9d320412274c2bb4f1d31ee32c74c360cd1d30c432474c290ce1d308e72874c335cc1d30d772074c23bcfed3169f2fb4c36fcded31f7f27b4d9da4eed30ba12bb4dada492916769b8d491da687527b69b2b496da61abe6b6994e992da62f56736985d594da665a66369864c90da6aad27d698600975a613aa6d6986ea935a61b4275698b8a82902aad322d3059d595a63f624569a7d49e5a652165969ba549a5a62f56496985d59c5a61bd651698f4d985a614b641698f9d9f9a694d25e69864c9b9a615364e698b4d9d9a614d656698b35999a62df646698fc39e9a63eda5a6984769a9a6a7523df2a534c3004e4d31fb12934c2da4c4d30a412134c5b04f8d30bc12e34c5ca4d8d368692634c2a24e8d308ed2a34c2becc8d3086b2234c5aecf0d30d352c34d0724106968698fd8921a61b8a70698404941a613b660698435901a615f67fa985c397ea63eda6fa9baa48f7ca9f531fb13bd4c2c1caf53088733d4cc42c8f5317ab3dd4c59acb7530deb35d4c7bec97531f6d39d4c23b4a7530a8931d4dd524101143a986009f6a63c725da98f279b6a652164da986949d6a6160e55a98f83996a62f5645a985359e6a6175659a9854d9a6a6148249a985b483262e3530c0128d4c3064c35308c120d4da2a4fd530d5f2f54dcaa4dd531e392754c793ced53290b2b54c2964cd530b072354c5eacf5530bab2d54c296cd5530a412554c2c842fb172a9860094aa6e95262a98bd590aa617567ca98b3d972a614826ca98b90932a61142098cba54c2c1ca9531e833254c361c89533df33c54d9524b1530903049f5a2a6627248a99edd82eaae1531fb12854c2bb4c1531ee32054c5ffcfe531fff2f94dc524de530d832794c210cee5316432b94c239cce530ae72394c335cf65316d72d94c35dcd65308ef2594c5a7ce6530dbf2994c7dfcc6531e132194c25fcfa530ddf2e94c33d4da5359492694dd8a4ea530d5f2a94da524ca5331392294c5d84f2530bab2c94c5eacd2531eeb2494c5d6ce2531edb2894c33ecc2530b072094c23b4fc53290b2f14c2a24dc530dc52714c20c43cf176298600958a63f6266298fc8918a612aa7a29bfa4968a685926a298f8c928a63e427229ac14948a62f5662298bb5908a62eb67c298f6d970a619f66c298583930a611da74299485950a61512642986e2910a63cf278298fa082382b0530c013414c7ec4905317253814c2eaca0530deb3014c7a6c80530a5b3fe4c7cecbf930a4137e4c5d049f930cc13be4d3724af931e3933e4c793c8f9316c53de4ca42cb793080935e4c5c1c9793088739e4c21aca793166b31e4c5aec87931efb3ee4c2cd4bb931f6d36e4c5ab410694dc98fd89d7262e4a55c9ad6499726127e45c9a0e49e7262d8a59c994859a726101249c984439c7262d5a51c98b35987263df61f6ca0e4c7ec4fd931e992f64c240cdd93) (ReplayFast.packedGroup 6 0x7d458bfa9751616566d458531935163ef20b22baa2c7ffcaa8b420532a2d25148a8b41453ca2c259cb28b0d5734a2d4c1415bd49458fff9c5163f4e5145842b98516a60a1f5ea0a2c3004fc8b1fb12f22c33b4dc8b1fff2722d9e14ec8b0ce12b22c7b84cc8b09e12322c3784f48b0be12d22c2b1cd48b09c72522c249ce48b1f272922c7a9cc48b0ce72122c33d4f88b4f992e22dd1c4d88b3cd32622d3214e88b1ee72a22c29acc88b0da72222c5fecf08b77852c22c24e4d08b1e612422d4264e08b1e752822c26f4c08b59d12022d54e4ff0b0a1d2fc2c91ccdf0b082927c2cb2ac184d77858be395e16d33270a8b3c2d96148f0b4b853dc2c2f9cb70b0b1735c2c2b5cb3094b858fff9ce16c70a5385a98287cdac70b1fff21c2dd614fb0b59852ec2c277cdb0b0cf526c2c8204130575858fff95616a60a09aeb2c2c7ffc8b0b0c973cc2d4c1417dd598586009a6163f6249858fff9c616c60a5185b0429861612a241858fa89fa1619a25e8586639ba161b2e4e85867a9da169f325685ba3899a1679a6468584eb9ea1614d65a8584bd9aa16990a4a8585cb9ca16923252858f4b98a16ca9242858f1c9f21612725c85860b9b216df220816a642c7b8ce90b0c032a42c7a0cc90b0b072242c221cf10b17ab2c42c59acd10b08472442c7bece10b16932842c2ab43ed960858fff90216a60a7f058b5397c16132e6f05906d93c16ea0a77058b3a95c1615ea67058bba91c162ebe7b05b98296c1612726b05ace892c16c8827290b982c7ffc94095305850194812c60b0aed2182c2e84fa0b6e052e82d5814da0b163d2682c79848a0975058fff9541641b66505857a85e7a8a0b1fff3c82d2814b20b0cf53482cd32c920b32d33882c29aca20b0c993082c31ac820b0b3b3f02dff64bc0b096105fb5b8163cc24e05840b9d816de3270a8ab02c7ffccc0b52052302c836cf40b0af52d02c5e7cd40b0d612502c5fdce40b7c1938545481619ea6205904087a0a840b17ff3e02c7ffcb80b0c7f3602c79fc980b0c673a02c299ca80b0a573202c595c880b0bb73c02c31bcb00b091f3402c2cfc900b0cdf3802d32e4a00b70a93002c5ffc800b0a0f3ffcc24e4bff353b937fcc2c1c9ff31f073bfcc5eacaff30a6b33fcc2eac8ff30deb3dfcc7a6cb7f30a5b35fcc211c97f30b3b39fcc5e1ca7f35bb931fcc35fc87f317053efcdd7e4bbf30ba136fcc35849bf37fd9062f5d7e63f6255f98b92997e63dc645f98bff9e7e6f6f259f9862f9a7e611ea49f9bfec9c7e62e9251f98501987e6e1f241f98b499fbe6a5f25ef98b629bbe610124ef986009dbe615da56f985d699be67dc646f98f1e9ebe6127a5af98b6a9abe614724af98b8a9cbe616420a40a97cc5ffcc5f31f8f217cc7a64f9f338eb2e7cc5cccd9f30b8b267cc26ace9f30c392a7cc7f64c9f33033227cc5c44f1f30ae92c7cc5e94d1f32943247cc2f14125d70f98fd8943e62e4a60f98bff903e63d8a7f7984e297de63f1e6f798f4c93de6101277799c7595de63d1267798b9991de651b62942bdbcc33b4b6f317ff35bcc26f496f36d7939bcc300ca6f3083f31bcc79d486f359d13ebcd54e4baf36ab9050e5b5e63f624d798b929d5e619da55798f71995e62ffe4579bd3c9e5e63f1e597984629a5e63d8a49798b629c5e6139e51798b49985e610124179bb3c9f9e6107e5e798f3a9b9e6b3a24e7991a3954e2ecf30aed2b3cc5eb4ccf33ee3233cc24f442917a798b92969e619da6a798b71929e617fe72798bff949e63ffe62799c75909e656d67c799a67971e62e666c799435931e6121674798685951e6171664798495911e6135678799e1d961e660666879841f921e62f4a7079abdc941e63d2660798562901e614267fb984e797ee63ca66fb998b993ee610c677b9862e87ff2af731ee333dcc5a4c8f731ea33ddcc26b47dc55bb98f719aee615c64bb986719cee62f2651c0a9dcc33b4c77317ff21dcc7984fb737cb92edcc260cdb73167526dcc2dd4eb73083f2adcd6744cb730a1d22dcd9104f3736ab92cdcd54e4d3730d7f24dcd3ae4e3731f8f28dcc5d24c3730b0520dcdb904fd7317332f5cc31ccdd7308f3142d53ae62e4a76b98f7195ae63d8a66b9864191ae610067ab9994596ae681421692b55cc5c94957317ff395cc20a4a5730c29315cc7e3c857308c504e75f2e62ffe5cb9862f9b2e611ea2e9aa65cc5ffce9730bc92a5cdef64c9730a0f225cc24e4f1731e612c5cc5ffcd1736139245cc260ce1731675285cc23d4c1730b75205cc317cfe73083f2f9cd6744de736441279cd54e4ee730d7f2b9cdb4e4ce730c83239cc5c94f6730aed2d9cc7b8cd6730803259cc28f4e6731693299cc338cc6731ec5219cc2b14fa730b872e9ccc6cc13516d398523934e614d6753999458320aaa731705329ccfeac8a736e413c9cc7fa4b273286b349cc5ccc92731ff3389ccf16cc381513994358f0eac2730c01209cc7b8cfc7317ff2f1cc2c1cdc731707271cc7c1cec7317ab2b1cc21accc730a6b231cc2eacf4730dfb2d1cc211cd4730b1b251cc5aece4730b3b291cc5e1cc4736fe9211cc35fcf87317052e1cd7f64d87308c1261cc5b04e8730bc12a1cdff64c8730c5f221cc26f4f07365492c1cc5934d0731fe9241cc20fce0732d8f281cc2dd4c0730c53201cd33642d257fd9847a9df62bfb3172537ecc2ea49fb308c506d45df66180257d986ea99f6613aa47d98b8a882eaf7b30aed2decc5ffcd7b37d5925ecd7664e7b37f5929ecc35fcc7b379d921ecc317cfbb308f52eeccc404dbb332d326ecd0e64ebb331392aecc3264cbb30b3b22ecc58f4656579d984aa967662ffe69d9af6c92766a3b271d985ba9fb62a3b317ff30ecc7a0c83b30c033f6cd9524107d5ed985839bb662e0e4ed98f839db662f5656d9843599b6614d646d986dd9eb663c0e5ad984239ab6616364ad98fb59cb66153652d98bff98b66ca9242d9841f9f36616ea5cd986019b3662ed254d8a66cc7b8ce9b31f93045a55366180264d98b92913663dc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163d312ac7ee43e3142558fd89f1562e4a5c558f719b1561bd64c5584239d1562e8e54558b49991561006445585699e1563d06585585d69a1562e0e485584049c15610d65055866298156150e17c2a02ac7b8cff2b17ff2fcac35fcdf2b4b9527cad9524ef2b083f2bcac300ccf2b0b7523cac7a0cf72b0b072dcac5eacd72b084733dc52e563dc673958bff94e5618be6395847a90e5665a67d95bf5297656f78a6d958507936562e0a75958501956563d0665958583916562f56799586f5966563d366995852d92656108e71958b49946563f6261958b92906562e927e95a97c97a562d8a6e95a798820229d2b17ab3b4ace6ac3f1d56958b9299a563dc646958bff9ea563d8a5a958bc99aa56158a4a9584e29ca563f1e529584e798a569e2a4295862f9f25611ea5c95b1649b25665a64c9584c19d256160e54958bd5992561756449586f59e2563d365895852d9a256f78a48958f4c9c256141e50958f0298256842a409586bf9fc5614065f1595b59bc5650d670f8a78ac5ffcee2b09552b8ac5d24ce2b0905238adac54f62b0b752d8acaf1c107d6b15860092c563f6273158bff94c563f226315b16490c5665a67d1584c197456160e6d158b83934563e0e75158bd59545610d665158535914561bd679158f4d9645614b6691586dd92456108e7115858d944562d7661158fb59045610127e158f4c97856982a6e15a10a938561afe7615b2a495856f6f26615841f91856141e7a158601968561b5a6a15854c9285658ba72158470948562e826215866093362842b0aed3e0ac7d8cb82b093d360ac28f43fb14c1586009d0562f5254158b609905617824cd8a20ac5ffcf02b7f09280a560567c6668159819920563e86701586828798aa02b32d3300ac5ffc802b1e613ff2c2584bfcb0a0f37f2c317c9fcb31013de25df96180257e58fd899f963ffe47e5a5729ef9619c25be58f709af9617c24be585639cf96138e53e5849398f963e4e43e58f539f7963f4e5de584b39b79619ce4de5867a9d79665a655e59f29997969dca45e586d39e796a3ca59e5a0f29a796174249e58f309c796d23217c6a8f2c24e4c3cb6c990be350796bdca7ee58f2682a9abdcb094d3772d95243dcd4ee58f719db96180656e58f4199b96160e46e58bd59eb961b765ae584239ab9643a22cc0a572c3004e5cb1fb12972c5c94c5cb1ee32172c7ffcf9cb1f912e72df994d9cb09512672c331ce9cb0be72a72c2c5cc9cb0c972272c365cf1cb08572c72c355cd1cb0ad72472c2204e1cb0d712872c33d4c1cb32d32072d0a14fecb61652fb2db594decb1ec527b2c7e4ceecb09832bb2c2c1ccecb170723b2c221cf6cb17ab2db2c21acd6cb166b25b2c7cece6cb0ceb29b2c7becc6cb0d1121b2c5db4facb3e532eb2c7cb410696d65bab2935963c9a1e96bab2c7b8caacb094d32b2c275c8acb65493cb2d3994172d59658f719a596172e496586019c5963d065165ba4c8c8e2c2cb1e6120b2d6b14102d7e658fff97996c4ca6e65b0d287d7a9ccb0c0328e25d9962e622c00ab32c2004cccb1fcb2332c58acf4cb1e332d32c2accd4cb1e732532c32cce4cb0db12932c5cc4160162658576909963dc67c658fff97196c34a6c65856f9319613be74658b5395196132e64658f9b91196135e786585f796196a74a68658baf92196180670658bba941963d066065858390196110e7fa58bd597e962cd66fa586f593e963e7677a586dd95e96108e67a58ba391e963df67ba58fea96e96f98a6ba58b4992e96155a73a598a482b4aa74b4da531d2c37a4874b09393ed2c7984bb4b0b0536d2c5d24ff014da58fff9d6962fee55a5a4d299696416e45a58fff9e69612c259a5b2a49a696129a0bdea4d2c7ffce34b1e3928d2dbe44131d61a5867a90696844a7a24bf52c7b8cbd4b0bab3752c31ac9d4b17ab3b52c29acad4b0b073352c291c44a546a58f30827daf54b165d0ff456a9650b66aa58f2892a96142272a5850494a961212080cb152c33b4854b16e33e52c79d4b94b59d13652d3f84994b08d53a52d6294a94b0b833252c5e0c894b0a633c52d549476fd58a586769a296e6025538a452c2004e14b0ced2852c2b24c14b16c92052c32dcfe4b17d72f92c2fa4de4b1ff32792c302cee4b1e332b92c5cccce4b1f732392c31ccf64b286b142d56c9619da6b258f3a97b12964b094d3992c57fca64b4325069f58c963cba1754a192c33b4fa4b1e752e92d6744da4b4fe12692c2874ea4b6441344455496174a65259435914962cc679258fb9964963c66172ab492c230c924b17d13892c2834a24b0bb13092c5b2c824b0d3304b95f8963ce65e258bb99b8963c664e2585599d8963f9656258b5599896155646259e598f33af44b1ee32d12cba6cd44b0b072512c5eace44b08472912c5a4cc44b08033d625089618027c258b92970963dc66c258fc8930963d8a74258fc995096138a642584c191096160e78258b8396096110e68258bd59209610d670258b35940961bd660258f9d9009619d67fc58b5d97f163df66fc5be6293f16106a77c59f2995f16126a67c58f60834428f8b0cad04045ef1618025bc585769af16f1e24bc593089cf16627253c5867498f162c7a43c5869e9f71614825dc58f419b71617824dc58f839d71645661ed4aae2d9b141aa965c58687917163fce79c585e396716b3a269c5a7f092716129a71c5b37885c3aa38b1e8330e2c2c1c838b17ab3f62c211c8d895ec5ace89bb169fc24ec5a7b89db16152a56c5850e99b163f3a1f54a362c5a4cf58b08ad3b9856b165d366ac5850192b162ed272c5858394b166c9262c5946090b162f561e9abe62c7ec4b98b17253662c7b8c998b1f933a62c2714a98b176d3262c5ab4101144c58f719e3162d2658c585569a3162e463ee2a462c79d4e18b4fe12862d0314c18b094d067f5031610027f458b8297d16137a6f458faa93d1611aa7745854a95d163d2a6745848a91d162e927b45858096d1676fe6b45941d92d1660267345849994d161762634586d890d161a66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6135c6c205c971b0a9939c6c260ca71b0b0731c6c5c1c871b17ab3ec6c21acbb1b0dfb36c6c33ac9b1b16bb3ac6c351cab1b7c8d06ce596363c9a458d8f4b9e6361306598d85769a6363f22498d85839c6362e0e518d8f8398636110e418d8bd59fa3610d65e8d85359ba362cd64e8d86fd9da36108e568d8ba399a3619d6468d8b5d9ea361a8e5a8d8fb59aa363df64a8d86ce9ca36991a528d840b98a36f91a428d847082a62f91b1ee32e46d3864d91b1f9313e5532362e92748d858295236891a648d84a68275a891b17253c46c7b8cb11b65493446c2e5c911b090d3846c7cb4a11b176d3046c2f34811b1f933f86cd994be1b16933786c585c9e1b16033b86c2314ae1b0ad33386c305c8e1b1fc33d86c268cb61b33fb3586df894961b1e173986c24c41b61530d8b9298c3615da430d8fc89f4363c725d0d849c9b436182e4d0d840b9d436118a550d8f62994365216450d85839e4362e0e590d8f839a436110e490d8bd59c43610d6510d8535984362cd6410d86fd9f836108e5e0d86759b83613b64e0d8b5d9d836140e560d8543998363ed6460d8fed9e8361b3a5a0d97d09a83616524a0d84709c836162a520d85a6988361b860cdca106c7b8cf81b1fff2e06db7d4d81b56f52606c3004e81b580d2a06c2e04c81b17812206c359cf01b4ff53bc25603615da680d8f7192036bfea700d8b4e940363d3a600d8589900369fea5e34bffac59ac2e755ff5abfa969d2dfeb096106f753fd6127277f58f309e7d2afeb1fff33fac33d48feb0af53dfac7d7cb7eb16df35fac277c97eb08b739fac26bca7eb17ef31fadcc1487eb75053efac24e4bbeb0d61385a5b7d63ffe4df584fe9d7d612ce55f586ab997d63efe45f5b6c282b7af3eb1fff2cfadbbd4d3eb0dc724fac5f9ce3eb08b728fac29dcc3eb177736c2507d63cea7ef5ace897bd6c88251b8b77ac7b8c9deb1fff3b7ad6bd4adeb0d97337ac2d5c8deb16d73fb85ebd6162a16d4ad7ac7b8cd5eb1fff257ad0bd4e5eb1ea7297ac359cc5eb0ae73fb850bd63ffe7cf5b7ba973d6a1ea6cf5ac7a933d691ea74f5867a953d615ea64f58faf913d613be78f5b85a85e7ab1eb0d83347ac36fccee948f58fff9c3d681ea4274a87ac587cc1eb1e9f33ba503d69b0a7f75845f97dd611fe4e74b7bac7ffc9eeb09af3bbac79bcaeeb08ef36c259dd61802477585769edd63ffe5b75a73a9add6102a4b75850a9cdd62fde5375844f98dd6133e4375867a9f5d6e8e25d759e699b5d6a40a4d7585359d5d612f65575a8ba995d63dc645758fb69e5d619f659758bd59a5d6108e49758b499c5d61aa60a8ca8bac7b8cc2eb1f5320bac5a4cfceb0cad1a79579d663561ee2b73ac8eac2d254e758fff9d9d6b8ea5675a33a999d619ea6504a33ac260cf4eb7a350fd8569d63f626a758576929d63dc67275b13a949d6a56a4d84b13ac7ffc84eb16df106d5f1d662160982ae3ac5c94d8eb0ced263ac2554e8eb70b52a3ac33d4c8eb6ab5223ad3614f0eb5e352c3adeed4d0eb7735243ad86d4e0eb093f283ac79d4c0eb59d1203ad9104ff6b0a1d2fdad46e4df6b1e4f27dac2314ef6b290b2bdac7f3ccf6b310b23dac30a4aa717bb58fd896ed62e4a6bb5865e92ed6fd6a73b5b0da94ed6127e63b58f3a90ed6b3a27db5a8dc976d63c9e6db58b62936d6521675b58583956d6110e65b58bd5916d62cd679b586f5966d63df669b58404926d6195a1f6cb8dac5c14a36b2b6b289c586d6bd6a41b584268f7cafd6b46b52c9a57ad61b0e6eb58bc393ad62f5676b5853595ad61bd666b58b7d9b8d28d6b1e753d5ad3f84b56b16950faa5aad63f624ab585769cad63dc652b586fe98ad62ffa42b59cf99f2d6160e5cb584439b2d62f564cb58b359d2d61bd654b5852d992d63df644b584769e2d63eda58b585449a2d6101248b58524830e2e16b1fff285ac5b7cc16b0ddf205ac836cfe6b73052f9ac59d4de6b1775279adac142ebd7735857695cd63dc66735867a91cd6cc6a7b35a6c296cd618866b35af1a92cd6aa6a7335867194cd61b0e63358bc390cd62f567d358535974d61bd66d358b7d934d6dc6a7535a192824faaa6b1dff329ac8aac8a6b17053c9ad8a94b26b093f349ace2ac926b0b07389ac221ca26b17ab309ac59ac826b0deb3f1ac7becdc695e35b90282c3adc6b1fb1271ac23b4ec6b1f6d2b1ac2a24c98966358fd8918d673e67a358583968d6110e6a358bd5928d62cd6723586f5948d63df662358476908d63eda7c35854491f12b86b1fb1361ac7b8c986b17ff3a1ac7ffca86b1ecd321ac2734886b173f3c1ac237cb06b0cf5341ac8fcc2ed948358fd89c0d615da50358f71980d62ffe40358fff9ff56163a5fd58b8e9bf563e3a4fd5844e9df5615ba57d58b0e99f56fbaa47d58f669ef56139a5bd58b9f9af5611be4bd5867a9cf562eda53d58f7d98f562cd643d584438ba6afbab17ff2eeac7ffcdbab754526eac5e34ebab77e52aeac31fccbab1e7f22eac319cf3ab0a672ceac295cd3ab165724eac2edce3ab0c6f28eac247cc3ab0b3f20eac337cfdab4ed52f6ac24e4ddab7d59050753b562ffe76d5a20a95b56ad2a66d5a02a91b5695aa7ad586a68317ab5ab17ab356ac2c1c5d354ad58fd89cb562e4a52d5867698b563dc642d58bff9f3562e925cd5a2aa9b3562cea4cd585ba9d356107e54d5941d99356b3a244d5a7f09e356194658d5850e9a356864a48d58f0a9c356141e50d586aa98356192a40d5beaa9fd562f565f5586f59bd563c0e4f5584239dd562e8e57558b4999d561006475585699ed56175a5b55859e9ad5610124b5584749cd56198a5355849798d56139e43558502890eafaab089b2eaac321cdaab0d8726aac7d8ceaab17c32aaac7ee4caab17690f8c515562ffe7955b1649655665a66955bb2a92556141e71558651945563ec66155a12a90556864a7e558bd597956107e6e5585839395618061e82bb2ac2bb4acab0ca3332ac7d8c8cab42553d2ac5eacb4ab0b07352ac321c94ab1e83392ac5f0ca4ab) (ReplayFast.packedGroup 6 0x7a9d85d896a7612466a9d8f3992a762ee6729d8f1994a761566629d8b5590a7615567c9d98198318ab93b0c01364ec2bb4993b36d33a4ed1074a93b09e5324ec7f94893b08153c4ec3054b13b0a15344ec229c913b08af384ec587ca13b1e9f304ec2a04813b09813f8ec2474be3b45cd378eccb4c9e3b55693b8ec5b54ae3b0def338ec5c948e3b1ee33d8ec7e44b63b461d358edc334963b3cd3398ed4814a63b2081318ec29ac863b5e753e8eca42cba3b1f6b368ec5c6c9a3b097b3a8ec5e1caa3b081f328ec5a3c8a3b08e13c8ec78e4b23b0a99348ed9524923b17a9388ed95d4a23b0b9f308ec7d4c823b0ae33f0ec5a4cbc3b1fb9370ec211c9c3b34f33b0ec5eacac3b21e3330ec376c3dc9461d8f719e8761bd65a1d840d9a8762f564a1d84b59c876160e521d8f23988763d06421d94859f0762d265c1d8b019b0762d1e4c1da6569d076103e541d8f1c99076ca920b9ea20eccb4cf03b69ed2c0edd1c4d03b3cd3240edb5b4e03b0a6b280ec5fecc03b4d85200ec3004ffdb1fb12ff6c2bb4dfdb1ee127f6c2784efdb0de12bf6c2f84cfdb092723f6c7c9cf7db1fa72df6c339cd7db1f0125f6c5a04e7db0b7129f6d8264c7db0a4d21f6db7b4fbdb0d9d2ef6d35b4a1316ded8fc8937b659d675ed8553957b611c265edac76917b6153279ed8f1c967b69c32360ab4f6c300493db1fb138f6c5c94a3db0aed30f6c7b8c83db0a653f76c3594bddb77cd3776cd82c9ddb1ee13b76c2784addb0de13376c2f848ddb09273d76c7c9cb5db1fa73576c339c95db1f013976c5a04a5db1e393176cf94c85db6d6d3e76d63b4b9db0aa73676cb3ac99db4d4d3a76c5da4a9db2e9b3276c2c1c89db17ab3c76c296c2fb158ed85769a3b63f2248ed84aa9c3b611c250ed854c983b6193240edbdb69fdb69dca5f6d8b1e9bdb6127a4f6d86d39ddb63d06576db2a499db63e0e476d989587b9af6db0aed2db6c260cd6db0b0725b6c5c1ce6db17ab29b6c21acc6db0dfb21b6c5aecfadb0d9d2eb6c237416696d6d916987daa9adb17253ab6c2b74aadb4c8532b6c369c8adb64993cb6c78e4b2db0aa534b6cd82c92db1fa5241a5c5b61742516db336985b63e4e416d864b9f9b6ef9a5e6dbb3693612dcdb096104f7539b6af9a0aecbb36c2584acdb1e4d04f7599b61802466d8fd89e9b6875a5a6d8fc09a9b610824a6d8fa89c9b619a2526d9969989b6b8da426d84b093592f8db1fa53a26571b62e4a6c6da7d6931b63eca746d8f30951b6102e646d854c911b61306786d8583961b63e0e686d8bd5921b614d6706d86fd941b616767a18b036c2bb480db0d3d3fd6c58f4bf5b09d537d6d3d343d054fad85769deb6e8e257ad9e6999eb614d647ad859d9eeb612f65bad8bfd9aeb612c24bad8f4b9ceb61baa53ad858a98eb692320d9ca1d6ddcb4fb5b6dad2ed6c2584cd596dada2d69b2b29b5b17b13ad6c5b8cab5b1fff32d6c5b3417a945ad86009e6b63f6259ad85c09a6b63dc249ad85f09c6b612c251ad8553986b659d641ad91699fab615da5ead859d9bab62ff64ead84ea9dab62f2a0d9cab56c230c3cc566ad860091ab615da7aad8ff296ab6114e6aad86f792ab61baa72ad849d94ab6167662ad8bd590ab614d67cad86f5972b6e19a34cab656ddf349b094cad8f719d2b6160e54ad86c3992b6f3e21e82a256cff4cf15b30332c56cf04cd15b1e632456c33b4e15b16e32856c350cc15b17432796502b619da7f2d8b7197cb6b02a6f2d85a193cb6ba420a1cbb96c5c94ae5b178d3396d1f348e5b08053d96d20b4b65b0de93596c5a14965b09853996df4b4a65b09613196db4b4865b1e4d0b575f4b612c25d2d8f2687e7ada5b752d2696c7934119d752db296954b63c9a095eb296da0b48a5b08c33c96c2004b25b17b13496c33b4925b16e33896c2ffca25b17ff3096c7ffc825b0c613f16c5e84bc5b17d13716c2c049c5b16333b16c2cccac5b1e333316c5ccc8c5b0c8b3d16c2b2cb45b0dcb3516c78ac945b172b3916c26aca45b30333116c318c845b1e633e16c7b74b85b0bbd3616c7e74985b085d3a16c7834a85b0bb93216c364c885b0d090fe65e0b6162a582d859483372d05b1e4d05af520b612c2702d8f2691932a05b1e610b7b580b62f56402d86f59c332ff9b1ee12fe6c2f847ca56fcd843c82ea29f9b0b691d495df36477670ccabe6dfd34cf9b7bc52fcc51f3618027bcd857696f36c79a6bcdbce692f363d9273cd8f308ab4aa79b09610b9b58f36180243cd85769f7363fca5dcd840a9b73613064dcd8f839d73614d655cd859d997363daa6ff4a2e6c20b459a579cd99699673612c251ccb4e6c5c94939b64cd0f715c7366aa60a12a8e6ddd34c39b1e4d20e6c2a9cfd9b23bb2f66dc334dd9b464d2766cc404ed9b0c992b66c2a64cd9b2e2b2366c260cf59b17252d66c7b8cd59b0b072566c221ce59b17ab2966c59acc59b08472166c7f6cf99b16932e66c7b94d99b0b252666c234ce99b0cd31404553363d6a0834b266c2c1c899b08873c66c5eacb19b166b3466c211c919b1fdb15a95c3363f6250cd8b92983363e9240cd846482022fe9b424d2fa6c2c54de9b4dc504c153d3645661f06bba6c3004ae9b1fb133a6c5c948e9b0aed3da6c7b8cb69b1e4535a6c3594969b1fa539a6d20d4a69b494d31a6c7b84869b0be13ea6c2a9cba9b3e5336a6cb3ac9a9b0d9d3aa6c37ecaa9b17fb32a6c5eac8a9b0a6b3ca6c2c1cb29b0a4734a6cd6ac3d05494da1129c5361306514d857698536160e414d8b839f9362f565e4d84359b9361bf64e4d8b5d9d9361b3a564d8f2699936f49a464d8f3082fdaf49b1fb12d26c2bb4d49b0a992526d3864e49b08dd2926c2a24c49b0889045a5093618027c4d930897136f1e26c4d8454931361b420a40ba26c3004a89b1fb13226c2bb4889b1fff3c26c7e04b09b08413426c7bc4909b0b173826c365ca09b08573026c355c809b0b573fc6c2b5cbf1b16d737c6c22049f1b1e813bc6c35c4af1b32d333c6d4c348f1b658d3dc6c2e84b71b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x588386fb9a20eaad24883849c9c20e2daa508386f79820efe064083a30e9c332fe0752052f81c8204de075e752781ca42cee07081f2b81d07d42d1d6703ad8191c0e1b8e7b038bf39b2b2b6076d6d3581d67f49607693d3981d680ca60756033181d640c86073cd33e81c29acba0717fb3681d36149a070c013a81c7ec4aa071ee13281c27848a070de13c81c2f8467d5590386009a40e3f6249038b929c40e3f22510385329840eef9a410384f09f80e1bc25e038f809b80e2d024e038fb09d80ec0da54ecab01c3004cc071fb12301c7d44f4070cd1229e5680e3dc66a03a9019280e2d267203ad6a8211aa40717253101c200c84071e833e01c2c1cb80708873601c5eac9807166b3a01c37aca80717473201c7bec88077bfd3c01cab6cb0071f493401c232490070d653801ddf34a007360b3001c249c80071f273ffec7e9cbffb0ce737fec5f1c9ffb1ee73bfed3b94affb0aa733fec78e48ffb71b512a05eff63f625bfd8b929aff6162e4bfd864b9cff610ae53fd856b98ff61ae243fd84789f7f6102e5dfd84eb9b7f63d2e4dfd849c9d7f62e9255fdb2a4997f6bafa45fd92a09e7f614ca4c84acfec7b8cd3fb527d24fed29f4e3fb0a6b28fec5e1cc3fb23bb20fec260cfdfb0b072f7ec5c1cddfb0887277ec5eacedfb086b2b7ec59accdfb0dbb237ec211cf5fb17472d7ec5aecd5fb1fdb257ec7bece5fb1693297ed0bf4c5fb5abd227e50bf62e4a7cfd8f71973f63eda6cfd8669933f63dca74fda106953f63e4e64fd864b8820289fb0c013c7ec7ec4b1fb1725347ec252491fb1f49387ec2324a1fb0a65307ec359481fb5d7d3fbeddf34befb1ee137bec2f849efb09273bbec7c9caefb1fa733bec339c8efb17c73dbec7b9cb6fb360b35bec2a9c96fb173539bec24e4a6fb71b531bec31b486fb25413ebec580c59815d7d84009b5f6162e4d7d864b9d5f610ae557d856b995f6102e457d84eb9e5f63d2e597d849c9a5f62e0a497d84de9c5f62c9a517db2a4985f6172e417d85569f9f62c065e7d85699b9f63f864e7dbf129d9f67826567d86d8999f61762467d85e89e9f616025a7d84d19a9f616621e16a53ec7b8ce4fb1f072ca6549f645a6627d8600909f615da7c7d8f71971f63f226c7d859d931f62ff6747d91dd951f61b3a647d858a911f6f5ea787d84c1961f61baa687d8450921f6160e707d8443941f62f56607d8b35901f6108e7fbd8f7d97ef62d266fbd956d93ef63ec277bd8f8095ef6110270ccb3dec30048f7b1fb13ddec37a4b77b639d35dec7e04977b084139dec5d44a77b1f5131dec2344877b0cd13edec7bc4bb7b0b1736dec325c9b7b08573adec2b5cab7b088132dec7a048b7b0d713cdec23c4b37b32d334dec7b8c937b4ddd38dec7a5ca37b5a3d30ded84f4837b7b3d3f5edaaf4bd7b0983375ec2c1c9d7b1f073b5ec5eacad7b0a6b335ec211c8d7b17873d5ec5a4cb57b1f2306715aaf615da4abd8f719caf69a9a52bd8b9298af63dc642bd8fc89f2f613065cbd85839b2f62e0e4cbd84439d2f62f5654bd8435992f62cd644bd8f9d9e2f6108e58bd86759a2f63eb648bd85039c2f6150e50bd8f7d982f62d2640bd956d9fcf61aca5f3dab9e9bcf61a224f3d96759dcf6d73a0834ab9ede0b4ce7b0b29239ec31e41b857b3d8b9296cf615da6b3d84c292cf62d0a733d9e6994cf614d6633d859d90cf62ff67d3d8b03974f62d0e6d3d86ce934f61b86753d858a954f619ba653d868c837528a7b3cd33c9ec29acb27b097b248c5a4f63dc6493dbdce9c4f61006513d8b9195572c27b1ee3209ed98f4fc7b16932f1ec200cdc7b1e83271ec2c1cec7b17ab2b1ec59ec9231663d8623918f610d67a3d8f3d92462b47b1725351ec2bb4947b1f91391ec20b4a47b7471311ec260c847b0d653e1ec7d94b87b0b07361ec5c1c987b1f073a1ec221ca87b17ab321ec21ac887b0a6b3c1ec59acb07b1f3b341ec59ec907b0dfb381ec33aca07b16bb301ec2a1c807b0d473feec2cecbfbb1efb37eec214c9fbb096d3beed0f74afbb0d9d33eec7cb48fbb08353deec5cd4b7bb179535eec344497bb098d39eec24f4a7bb0ca331eec98943e3143dd85769f7762eba5dddbd7a9b776a99a0934a6eec5c94ebbb0aed2aeec7e44cbbb095522eedbd74f3bb09d72ceed4974d3bb1e3924eec305ce3bb290b28eec2c1cc3bb1f0720eec221cfdbb17ab2f6ec29acddbb166b276ec2bacedbb0a5b2b6ec37eccdbb0847236ec5d1cf5bb1f6b2d6ec5e1cd5bb1efb256ec2384e5bb6cdd296edd1c4c5bb1f65216ec2a64f9bb0c992e6ec2ca46cb96cdd8b929337615da74dd8f71953762d2664dd8f01913761a4a78dda86e963761b3a68dd859492376113270dd84568dea2a1bb1f91306ec5da481bb59653faec28e4bebb0cb50bc85bd762e4a4f5d85769dd763dc6575d8fc899d76130a475da2ae9ed76dada5b5d84709ad7615324b5d864c9cd769732535dae4498d762d26435da6569f5762f565d5d86fd9b5761b3a4d5d84019d576127a555d8f41995765a360ce2a2aec5c94f2bb0aed2caec7e44d2bb082d24aedd1c4e2bb098328aec3594c2bb0b0720aec5c1cfcbb1f072f2ec5eacdcbb086b272ec29acecbb0dfb2b2ec351cccbb1f6b232ec5e1cf4bb08532d2ec2384d4bb0ce3252ec330ce4bb71c1064c549762e4a625d8576909763f227c5db2a497176172e6c5db5ce931768f3a745d841695176e8e2645d84c1911763eca785d8583961762e0e685d8f83921762f56705d84359417614d6605d86fd9017619d67f9d8b5d97e761a8e6f9d8fb593e7611c2779d854c95e761932679d93e58d9728f3b1ee33dcec5a4cb73b3dbb04235ae762c064b9d85568c8e2e73b1ee329ced92141305639d860090e763f627d9d8b9297676b93a6d9d8402936763eca759d84c295676190a659d8b42916769b0a799d8f709667617c2699d8493926763e4e719d8fd39467619ce619d8f7390676144e7e9d861397a7643666e9d8ba493a76179a769d852695a761186669d8be891a766cca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75138f1c9544e127265138bf09144e171e791384079644e52166913bbf19244e160e71138b839444e2d0a61138bd59044e10d67e138b679784e3e766e138b5d9384ed24a7613841a9584e2c2a0b34b309c33b48c2708733d09c31ccb4271e333509c5ccc94270d4b3909c7f2ca4270a4b3109c2ad484273e333e09c2354b82716951e895b04e2e224c138f019d04e3d065413bed19904e160e441384469e04e2f5658138b0d87922d02717252409c2ab4e0276fe32809c2c94b3c5601384c29df8a80273e2b04045ff8e864a5fe3865e91ad2dfc7160327f1c2ab4fb4577e3857695f8e130667e3858391f8e2e0e7be38bd596f8e10d66be38f9d92f8e1bf673e3867594f8e2d7663e386a390f8e106a7de3a6f183672bbc7091536f1c58a417714de385769d78ef59a55e3a3789978ef91a45e3846e8ef82f3c709391b695678e3f6269e391dd9278e101271e391f98f7a2a3c70c0130f1c7ec483c71ee33f71c7e04bdc708413771c5d449dc708d13b71c7bc4adc70b173371c325c8dc708573d71c2b5cb5c708813571c7a0495c70d713971c23c4a5c71e973171db5b485c732d33e71d3e8cb9c74ce33671d6e746b554ce384009d38e2e4a54e385769938e3dc644e38f419e38e160e58e38b839a38e110e48e38bd59c38e10d650e38b359838e175640e38f8d9fd8e3d365f63852d9bd8e1b764f6386fd9dd8e108e57638ba399d8e19d647638fad9ed8e2d765b638fed9ad8e3df64b6386ce9cd8e2d265363862998d8ef4c6436384029f58e3eca5d6384329b58e129a4d6384eb9d58e115a556385699958e2eda45638fe19e58e179a596384869a58e134649638f0b9c58e2e9251639b329858e2c2e41638b429f98e102e5e6384de9b98efc4a4e639ad29d98e1762566386d89998e17a24663859882c02f4c717252d31cf63cd4c75fa32531c2524e4c70d652931d4e8cc4c71fc32131d518cf8c7094d2e31c275cd8c71f052631d9524e8c709a322315518e127264639e048205a88c70b973c31cf4acb0c708173431c27a490c77e253831cb564a0c7243b3031c7a6480c716173fd1c2aa418f15fa38b929be8ecb861ee4a7d1c5c94ef471ee32bd1c280ccf471e8323d1c2c1cf74717ab2dd1c211cd747169325d1c3494f58973a3b22087fa2a747172531d1c299487470a6d3ed1c7a0cbb4734731f715b68e18024da38fd89d68e2e4a55a385769968e3f2245a384169e68e9c8659a399699a68e130649a385839c68e2e0e51a38f839868e110e41a38bd59fa8e10d65ea385359ba8e2cd64ea386f59da8e14b656a38f9d99a8e2cf646a386fd9ea8e19d65aa3850d9aa8e3eb64aa3851d9ca8e2d7652a3854398a8e1a8e42a38fb59f28e3fb65ca38f7d9b28ecc464ca3b5119d28e2c3a54a3ae919928e119244a385329e28e1aca58a38fb29a28e14da48a3b8669c28e10a650a38ba89828e3ea240a384689fc8e19a25f2384409bc8e112a4f23a2e69dc8e116a5723841a99c8e1a22472386019ec8e129a6b22ad91c30a43fd16b23857692c8e18aa732385e194c8e171a6323863c90c8e127a7d238b2c87f62ba471fb13691c5c949a47176d3a91da48caa471e653291d648c8a4761433c91d588c8f895923b89183002d2470c012491d848ce247088130a15448e12520c78b091c7ec4824717253f11d0894bc471ee53711c59249c4708093b11d850cac47230506005988e1802462385769e88e3fca5a23860a91732d4470aed2511d708ce4470c972911c34dcc44770cd2111c3674f84763c30bb65708e15da6c23a2119308e162e74238b1b9508ee19a6423a5e18367288470c013c11c2bb4b04767c33411c272490470dc93811c5f9ca0470c813011c3474804770cd3fe1c5db4bf87089537e1d17349f8708353be1c5ed4af870bb5041c59f0e15da47c386ce9ef0e97865bc3b8669af0e15ae45c2a5e1c5db4e7870aed29e1d0f0cc78742252ae150f0e2e4a7dc385769770e9b866dc38f329570a9b870aed3ae1d970cab87694304295970ef8da1724a2e1c3004f38717252ce1c2bb4d3871f9124e1c2524e3870d6528e1c7d94c38770cd20e1c214cfd8708572f61c2204dd871e812761c7a5ced871e432b61c7b0ccd871f5d2361c330cf58708e12d61c585cd58709d72561c2a64e58709052961c205cc587243b2161c26f465757cc386009730e3f626cc38b929330e15da74c38fc89530ecf7a64c3a5219130e105a78c3ba389630e130668c38fa49230e119270c386b29430e160e60c38b839030e3e0e7f43844397d0e2f566f43843593d0e14d677438b3595d0e1bd667438f9d91d0e1bf67b43851d96d0e2d766b4386a392d0e3ed67343859d94d0e3df66343842990d0e12da7d43a7219750e10126d438fc09350e1082754384409550e3d0265438fb09150ebc867943b8a19650e1b3a69438bae9250ebaca45ccb8a1c2bb4a287161d30a1c7cb4828708353f21c22548b995e43ab219b90e2f2a09d4a721c3004ec877fcd0fd85590e180266438fd89190e15da7a4384049690e87ba6a438fc083672948717253921d8a0ca48708053121c7d9484871e653e21cf34cb8870a6b3621c7dac98870b3b3a21c25eca88717fb3221dce0c88877f833c21c2bb4b08750433421c227490874d033821dde0c9b095043a93e9810e1b8e40438bf393612ff070c012fc1c2bb4df071fe527c1c20542da97783860095e0e3f626783842091e0e3ea27b83866896e0e9232627cb5c1c5c9497071e8529415ce0e3f6253838b9298e0edd064383a6c29f60e162e5d83864b9b60e10ae4d83856b9d60e1ae2558384789960e102e45838f4b9e60e47765983849c9a60e2e924983b9ce9c60e4a825183b2a49860e5076418384eb9fa0e3d0a5e83921d8585add0709272741c7c9ced071fa72b41c339ccd0717c72341c2a9cf507360b2d41c24e4d507739d2541d07d41b4d7283b2209b902a50717c30bb158a0e1802428385769f20ece065c8384f29b20e3fca4c83840a9d20e114e5483854b9920e115e44838b0f9e20e3d3e) (ReplayFast.packedGroup 6 0x24192d05c2c1cd41717ab2505c586cc9e5720b85769482e3dc6620b84c19082e160e7c0b8b839702e110e6c0b8bd59302e10d6740b8b359502e1756640b86f59102e2c36780b8f4d9602e14b6680b8f9d9202e1b76700b86fd9402e2d76600b8f7d9002e1b3a7ff385ce97fce93e66ff38ba493fcec9e677f38b7b95fce736667f3a5f991fce155a7bf3b40996fceb3c66bf38ba9985ca97e70c0139f9c5c94a7e7083531f9c2ebc87e752733ef9c79d4bbe70a4136f9cbbfc9be708ad3af9c5cccabe759e332f9c31cc8be70b253cf9c32c4b3e7165134f9c5c443c9149f384479c7ce3d3251f385ff987ce3ffe41f38ba49fbcec9e65ef38b7b9bbce73664ef39c759dbce2e6656f3863999bce1a1646f384959ebce3ffa5af3842c9abce2fc24af384089cbcea9e652f3841a98bce175e42f3859a9f3ce3cea5cf398499b3ce2c2a4cf396009d3ce6f3608d4aa79c580c615564f38b92913cea1e678f38b01963ced73a68f38556923ced02670f3859289bf2a1e717253079ddf8c81e716853fb9c2434bee708ad37b9c353c9ee7176d3bb9c2f346cc957738f7199dce129a4773adb99ee72f6e70cb510a056dce3f626b738b9292dce18a67373af3994dce2c066373855690dce3d067d738583975ce110e6d738bd5935ce2cd6757386f5955ce2c36657386dd915ce3df679739660965ce7bd26973b866925ce101271738592945cedfc661738446905ce17221e48bf39c5aa41ab15e73a8499b9cecb664e738f1f9d9ce1b4e5673855b999ce1a7e4673bbe69e9cebb665a738f829a9ce2e924a73b5d99c9ce84e61ff6a939c7844c4e71f15059a509ce18027c738b92971ce15da6c738486931ce115a7473acf1951ce3d1264738592911cebc6678738567961ce130668738583921ce2e0e70738443941ce2f5660738435901ce2cd67fb385d597ece2c366fb386fd93ece2f3677b38f7d95ece1b3a67b38bb691ece179a7bb399fd96ecefa660d8eb5d9c5c949767090d39d9c22b4a76759e331d9c7a2487675e333ed9df8cc159d5db38f1c9b6ce12724db384d29d6ce2d4a55b3b75987fdacb67723322d9c5cdcf3670aa72cd9c257cd3670b5f24d9ddf34e36776b328d9c78e4c367093920d9c2694fd6716a52f59c2fdcdd6777e32759c243484a576b3a29995ace17ee66b38b8291ace2e9274b2bd59c7ec4b5671ee33559c7eb495671f533959c334ca5671ead3159c5cd4856708093e59c244445b55cb39e0f832aad96738eb2659c5ccc528574b38b92952ce121a64b38456912ceb3c678b38f44962ce164a68b3af19922ce119e70b38600942ce2e4a60b38576902ce13067f33858397cce2e0e6f33844393cce2f567733843595cce2cd6673385d591cce2c367b3386fd96cce2f366b338f7d92cce1b3a73338bb694cce179a633399fd90cce3d1e7d338462974ce15526d338bac934ce3c2275338520954ce3d2265338658879228a6717493c99c7c14b26717253499c2434926708ad3899d678ca2671e893099d78cc826708cf3f19c5a14efc55e338bd89b8ce2dc64e338be89d8ce6cca563385d8998ce3ce646338f199e8ce3ee65a338b559a8ce12e24a338be68284ae4670c012919c2bb4c46748332119c2724f8670dc92e19c2ddcd86708f72619d9524e86717252a19c78e4c86779e32219c7f5cf06708652c19c780cd0674b911485520ce180270338fd8940ce2e4a6033bde9900ce13c27fd386f097f4e19ce6fd3af7293f4e127277d38be395f4e1a4a67d38f0191f4e6c920c38bde9ddf34b7a77f5335e9d474c97a7654939e9c5d24a7a7283b31e9c5c9487a708ad3ee9d678cbba71e8936e9c2c949ba759d33ae9c2ec4aba70a0532e9c5cbc8ba709a33ce9c780cfb4559d384009a74e2f6249d385e89c74e13a25ad2a8e9c57fcc3a7174920e9c7c14fda7283b2f69c2ec4dda708012769c5ec4eda708ad2b69d678ccda70bd12369c2744f5a71e892d69c25c4d5a71f732569c23cce5a71e332969c5cccc5a708732169c2cccf9a7309305805734e19da6cd3bc699334e17da74d38aff9534e1a1e64d38b829134e137a62a4bc69dc34cb1a7170f3469d910491a746b525925c34e7c6650d3a35a9834e11aa40d3ac5299712fea70aed2fa9c78e4dea7093927a9c2694eea716a52ba9c260ccea70b0723a9c5c1cf6a717ab2da9c21acd6a70dfb25a9c281ce6a70a8729a9c3674c6a76d5321a9c343cfaa7090d2ea9d094caca56d538b929354e19da75538b719554eefc6655384329154e3cca79538b429654e121a6953a9c99254e1b8671538fc19454e2bfe61538be79054e2c9e7e53b4929794e16526e538b0a833729ca70dfb3b29cd1cc3d0556538b929994e19ee46538b879e94e1a4a5a5384569a94e87224a5394859c94e118a525384439894ebb260af6a129c3004f8a717252e29c2bb4d8a708652629c7994e8a753932a29c33dcc8a71e032229c22b4f0a7290b2c29d678cd0a77da32429c2c1ce0a717072829c7c1cc0a7088d2029c268cff2717ab2fc9c21acdf270a6b27c9c2eacef27161b2bc9c37eccf27179b23c9c5b6cf7271e492dc9c3674d7270d8525c9c7a44e7270aa9244954e4e2e4a6393988090e4e2d0a7d938f019564abb27366536c9c59ac9b270bcd3ac9c7bec2ed9559385769964e3d064593920c9e64e160e59938b839a64e2f56499384359c64e2c36519386fd9864e2f36419385039fa4e150e5e9386ce9ba4e1b864e9384569da4eb3c65693bed199a4e111a46938f249ea4e85265a9386009aa4e129e4a9385949ca4e3d225293866e98a4e3e2a0a40a149c22b4f92759e32e49df68cd927176d2649c2234e9270bcd2a49c7924c92736652249c3004f1271f0f2c49c7a44d1270b292449c2904e1271e110bac5424e2f6260938b929024e2dc67f13866697c4e159a6f138b6693c4e3f4e771384db95c4e137e67138fcf91c4e3f7e7b138bef96c4eef9a6b138f3a92c4e115a7313acf194c4e2e9263138f8290c4e164a7d13b6099744ecc266d138b289344e14a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401b85358236affd71fff2ff5d4facdfd716bd27f5cf2ccefd709bd2bf5c7f2ccfd71e3323f5c79ccf7d7178b2df5c2b2cd7d70bb125f5c7fd4e7d70bd1068a54faed5d663eb8b1790fae9bd67deb8f11977ae2cd26debae59982aa9bd77cab3af5d82acabd749eb32f5c78cc8bd71e733cf5c7fccb3d70db134f5c7de42fd149eb86769c7ae2c6651eb8fe5987ae143a41eba9559fbae10165eeb85059bbae1a664eeb84599dbae2d9656eb85b999bae181a46eb86d89ebae17a25aeb85988b002d5d70b792575d43ace5d77bab2975c7fa4c5d71ff32175c202cf9d70a0b2e75c78ccd9d70d332675c22cce9d70d2b2a75c5b2cc9d70b732275c32acf1d70c0d2c75c36c4d1d760ab2475c2f44e1d776650591543ae19da60eb856e903ae2dda7f6bbdb597dae3c666f6b8f6593daea6d6776b8b1195dae1a1a676bb05591dae17ba5cb2bdb5c33b4b6d71ff335b5c5cac96d717e939b5c3774c155536b840098dae2e4a436b86769f5ae3ffe5d6b85399b5ae80d64d6bb0559d5ae3f86556b86ee995ae2fd2456b84059e5ae1816596b85059a5ae1a66496b8b999c5ae1166516b8fc5985ae2d96416b86399f9ae16e65e6b86069b9ae3fea4e6b86d89d9ae17a2566b8b0a999ae1162466b868a9e9ae10425a6b84aa9a9ae61264a6b86289c9ae2fbe526b8bf0989ae3e5a426b84819f1ae16725c6b85129b1aec0d64c6b91bd9d1ae2d06546b8583991ae2e0e446b8bd59e1ae10d6586b9f719a1ae2d76486b86a39c1ae105a506ba66c8c652c0d7662b3e61501ae19567fab855597eae11666fab855993eae141677ab8bb995eae2fd267ab86d891eae3cd208b0bdd5c33b4b75749ab35d5dd6ac97570a1d39d5c7974a7571ff531d5c2b2c875716cb3ed5c78ccbb570d3336d5c34ac9b571f2b34d55d6ae3f9655ab8415996ae3c6645ab86999e6ae2e5659ab85959a6ae164660aaa4d5c33b4e3576eab28d5c2874c3571fcb20d5d5994fd571e332f55c2f445ca96eab867693aae3cba76ab851495aae3fea66ab856591aae2d967aab8f1996aae1a666aab960092aae12e672ab8b98836c2a55748ab040058aae19da42ab8bce9ea92f95708012e55c33b4d957172b2655c32ace9571e332a55c22ccc95716332255c7f2cf1570a0b2c55c2874d1573cb32455c5fa4e1571fe92855c29a4da0160ab8631902ae14c67f2b92598f2cabe570ced3795c5cac9e570cab3b95c78ccae5708b33395c7f2c8e570a0b3d95c2874b6573cb32d915acae3ce64b2b8bb99ccaefc4a532b8f1998cae1566432b8fe59f4ae2d565d2b85559b4ae79664d2b98199a2b2ea5717252a95cba6cca570a252295da4acf25708872c95c79148255692b8b92924ae5d36712b8512944ae110e612ba41a904ae2cd67e2b8fed87b92bc570ced3715c598c9c57179d06315d8ae6066562b8f1985aaacc576da32315d478cf457722b3be5568ae2e4a6a2b864287fe29457402b0b495c8ae2e4a522b8f71988ae5d36422b85839f0ae2f565c2b84239b0ae2d264c2b86929e892e8570db12a15c2ec4c85708012215c5ec4f05759d32c15c2f44d05709892415c78c4e05726bf0580540aed15a1662b015c24442e69402b8fd89ff2e2e4a5fcbbd629bf2e115a4fcb85928f712ef9708012be5c5c94cf970ced23e5c2bb4f7971ee32de5d252cd79709e525e5c3794e7970be529e5c5f94c7971f2721e5c34dcfb971f2f2ee5c307cdb971e0126e5c27bceb975b9d2ae5ddf34cb97169322e5c5d24f3976f4b2ce5c78e4d397093924e5c5a94e3970a8f28e5c27dcc3970d2520e5c780cfd97290b2f65cc404dd9724192765cb064ed9736492b65c2c1ccd9708872365c5eacf597166b2d65c586cd5971f3b2565c37ece59717472965c7f6cc5970d9d2165c2ca4f99764cb2e65ddf8cd997410b2665c5a14e9970d9f2a65da4942e9d64cb86009132e196a78cb85569632e73e268cb94e09232e4c5270cbb5ce9432ed21660cb8fd49032e70867f4b997e97d2e55c60a40b7a5c5ec49e971fff3ba5db52cae971fef33a5c79d48e970d553da5c212cb6970c4b35a5c292c96971e3339a5c34cca697173331a5c7dcc86970db33ea5c5b2cba970c732d525b52e2c064d4b85569d52ed026554b8f419952eb3c6454b85839e52e2f56594b86dd9a52e3e1a2642a4a5c3004e2970aed28a5c7b8cc297470b20a5c7f94fc9708152f25c3054dc97099d2725c229cec9708af2b25c587ccc971e9f2325c2a04f497091d2d25c37bcd497404b2525c5a4ce49708472925c5eacc4970b072125c7a0cf897290b2e25c5a3cd8971e392625c2534e897641d1f205512e3ee6644b84799112e19e6784b8f199612e2e66684b85599212e2e56704b86159412e1b56604b9f198e2ea809717253fc5d7c2cbf17081f37c5de62c9f1708053bc5c5a94af17641d33c5c28148f1709053dc5c30bcb7171f4f35c5c7894971708a339c5c780ca71753a331c5c7ec4871717253ec5c7a0cbb177da336c5c2c1c9b1769cd3ac5c7ab4ab1717ab32c5c33148b170deb04045e62e3f62598b8b929a62e3f22498b84c19c62e160e518b8b839862e2f56418b84359fa2e1bd65e8b84ad9ba2e19d64e8b84f59da2e3eb6568b8b5d99a2e150e468b849a9ea2e166a5a8b85e69aa2e185a4a8b8fd69ca2e1a22528b840498a2e164a428b84a69f22e13865c8b85cf9b22eca924c8b849c9d22e134a548b86fb9922e3c06448bbed19e22e2e4a588b84189a22e121a488b84d19c22e6cca508b8b5c9822e3e9e408b8b429fc2e12521e78af85c580cde170aad2785c7a0cee171fb52b85c2c1cce1717ab06dd51c2e2f627b0b8b7196c2e3dc66b0babb992c2e3ce2730b8bc294c2e3f0a630b849390c2e2c6e7d0b8fb79742e10e26d0b85389342e1bc6750b8b579542eb73a650bbbe69142e2d26790bbf059642e129a16eeb485c3004921759e33885c7a44a2171e493085c7a841471410bb00985c92fc171f052f05dc82cdc1709392705c2694ec1716f72b05c780ccc1709832305cb064f417) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65fb8f7d917ee2f5679fb8b35967ee1bf669fb84438b25a93f71fb138fdc7b8ca3f77cc330fdc291483f70d133f7dc2934ddf55efb8ba082902ddf70801277dc5ec4edf76b2b2b7dc2ec4cdf70db1237dc2b44f5f70bd12d7dc2744d5f717d1257dc58c4e5f70b4f297dd43ecc5f7086b217dc2b6cf9f717072e7dca42cd9f70c8f267dcadace9f73b9b2a7dc25c4c9f73cb3227dc24c4f1f71e312c7dc20bcd1f70b01247dc2fe4e1f71fc31e09543ee15da60fb8fad903ee150e7f7b863c97dee2cf26f7b8fae8270a9ef71ee33bbdc224caef70c9333bdce7cc8ef770cd3dbdcda9c160d5b7b86579adee143e77cca5bdc7bdce6f70c0f3be654dee162a2cd2b1bdc2bb486f71ee33ebdc2ffcbaf7169d36bdc7a749af708433abdc310caaf7164332bdc5c4c8af71f133cbdc2b9cb2f716d734bdc23bc92f70dbf38bdc7bfca2f70d5f30bdcd16c82f777cd3f3dd0eecbcf70805373dd99ec9cf71dff3b3dc2d34acf762c90bb1599ee1002467b8bd89e9ee2e4a5a7b8f269a9ee149a4a7bbc3d9c9ee161e527bb595989ee1762427b86d89f1ee17a25c7b84e89b1ee2fa24c7b8fe79d1ee110a547b8597991ee1262447b85988b202f0f717252c3dc5a14d0f71fcf243dc260ce0f70b07283dc7c1cc0f70887203dc5eacff770a6b2fddc59acdf770bab27ddc2cecef771efb2bddcc4e4cf7708ed23ddc3754f7770bcd2dddc5854d7770a4d25ddc5f44e77708c329ddc2ec4c77761250f0650eee3c9a45babeddc2ffcbb7717ff36ddc7ffc9b770cb53addc240cab77097532ddc806c187145bb8fd89e6eef8ea59bb8f829a6eec97649bb94859c6eefe7651bb8587986ee857641bb8fb69faee11da5ebb86169baeef5764ebb84049daee2c9256bbb79d99aee1bb646bbae5d85f6af5770deb2d5dc5facd57717ab255dc29ace577089b295dc24ecc5770c6b21cc50aee19f67cbb8b7d972ee2f566cbb8535932ee175674bb854d952ee16764398b25dc7ec489770b073c5dc221cb17717ab345dc59ac91770deb385dc7f6ca1771efb305ddbcec8177753b0fb65fcee3c9e5f3ba79d951c2de77653b0b9253cee3f62773b8b9295cee179a673b861691cee149a7b3b99fd96ceed6566b3b8f4492cee1b62733b840494cee2c62633b849890cee17d67d3b8597974ee10d66d3b8512934ee15b60bf8ba9dc23b4aa77164917b9594ee85ea1ee4a29dc3394ef99793b8b92964ee158a693b84168fe4a92770b1506ce5c4ee2e4a513bbf1d984ee2f1a413b859c998aafc7717252f1dc2ce4f9856e3b840887e629c7717b13b1dc33b4ac7716e3331dc5ffc8c771fff3d1ddbb6cb477503b351dc5d0c94770d43391dc2874a4771fcb311dc30ac84771e333e1dc5cccb8770d8b361dc372c9877172b3a1dc23cca87709ab321dc7f348877286b3c1dcc0ccb0770a13341dc342490771663381dc794c2f49503ba7ed980ee1416403b96c79ff6e11665fdb8f699bf6e19561e62a7edc2004efb717e92bedc7fa4cfb75ddb23edc78ccf7b716332dedc7dccd7b70bf325edc7f2ce7b7579b29edca1acc7b7530121edc25a4fbb7162106d85776e10026ddb8bd89376e2ffe75db8fff9576e10e665db86e59176e2e5679db8f319676e174a69db98199276e13a671db84d59476e3f9a61db8b999076e12127edb9f8997b6e18420c50b76dc33b49db77cdb3b6dd096cadb73033336dc7b4c8db716ab3d6dc26acb5b72d8f356dc78cc95b71733396dc7fa4a5b70acb316dc30ac85b773010ffa5f36e10025cdb86769b36e2dc64cdb8ba19d36e118654db86a19936e143a44db8fe59e36e185658db8b159a36e3c6648db8b999c36e156650db84399836e13e640db8ff99fd6e1b165f5b85659bd6e2e564f5b84799dd6e1356575b865999d6e2fd2475b8ff49ed6e50d65b5b98199ad6e14264b5ba82d9cd6e2cc6535b8f2998d6e1402435b86109f56e2f4a5d5b8f149b56e17320c50a6adc5ec4eab717252aadc5b8ccab70bff22adc5ffcf2b71fff2cadc7d34d2b708cd24adc3334e2b70acd28adc2e9cc2b71fa720adc215cfcb709b72f2dc21bcdcb7161f272dc2cfcecb71f3f2b2dc22fcccb716bf232dc26fcf4b70dbf2d2dc31c4d4b71671252dc5f8ce4b71f5f292dc28ccc4b70cf535cd5096e19da7c5b8f319716e2e566c5b8f959316e1956745b8f199516e1a66645b84599116e3f96785b8b659616e1416685b850e9216e3fea705b8f2e87fa2a0b70801302dd7e6c80b70b013fcdc790410195f9b84009be6e19da4f9b86a09de6e3cba33d2abcdc33b4cf37163323cdc7f2cf73752ab050e56e6e118660aab5cdc33b49737174939cddffaca7371e4331cdc5d0c873708c33ecdc5b3cbb376e1b36cdc28749b373cb33acdd866cab37166932cdc5fa48b371ff33ccdc282cb3371e3334cdc22cc933738a338cdc2dcca3370bd105d85866e1002419bae8d9fa6e3c665e9b85399ba6e3d964e9bab8d9da6ec536569b8bf499a6e3fd2469b8f349ea6e58025a9b84589aa6e17a24a9b86a09ca6e1b62529bb09282032c5370801214dc5c94f9370a0b2e4dc582cd93708b3264dc2acce9370b732a4dc792cc9370db1224dc2ec4f13708b12c4dc5fd4d1371e21244dc5d54e1371f9f284dc7934c1370b39204ddf30cfe3737812f8dc5fecde372b81278dc29acee3717eb386655c6e19da671b8b1191c6e161a7b1b8b9896c6e1a1a6b1b960092c6e17ba731b85e894c6e2fd2631b85d890c6e14167d1b845982dcaba370801368dc33b49a371e733a8dc7fccaa370db1328dc2ec48a3717e93c8dc2f44b2370ddd348dc2f7492371e69388dc2c04a2370933308dc34cc823716733f0dc272cbc370d0d04585b86e10024e1b8b929d86e3f96561b8b159986e3c66461b85599e86e3ce65a1b8ff99a86e19664a1b86d89c86e1762521b85689886e17a2421b85809f06e2c425c1b85989b06e2fd24c1b85f49d06e2c5e541b8b9e9906e5156441b85e49e06e110a581b8f269a06ef986481b86729c06e12ca501b9a659806e1af2) (ReplayFast.packedGroup 6 0x1ec32673d512ce9cf09cf2a73ca1acc9cf6b2b121d5139e164278e78f909639e12060838b473c7ec491cf17253873c5894a1cf16493073c212481cf0ba327b35fd9e3f625f678b929bd9eeece63a6a7b3c7bd417197767860095d9e2c5a6767ab1191d9e4f962f92bdb3c5c94b6cf35410f715ad9e2e420a40a5b3c33b4e6cf17ff29b3c20fcc6cf59d121b3c2874facf3e332eb3c21348d696d678bff9359e3c727567849c9559e3f1e6567b1c88283a8acf1e333cb3c22ccb2cf16ab34b3c32ac799d4967a0b39c59e170a51678fd79859e3cde4e66a0b3dd99cfccf0cef2f33c2efcdccf08ff2733ddfec810d766785769599e3dc66667a4439199e12aa7a67af939699e193a6a67854e9299e1bfa726785fe9499e1126626786499099e2e3e7c67845f9719e3c3a6c679cf99319e9ef6746785839519e2e0e64678f839119e110e78678bd59619e10d6686785359219e2cd6706785d59419e1bd6606786dd9019e14367fa7851d97e9e2d766fa7854d93e9e3fb677a78f7d99e9aaf4f43a7040459e9e3f6247a78b929ee9e2e925ba78f829ae9e2c9a4ba7aad39ce9e3f4a53a7a1d398e9e124a0808a1d3c30b4fb4f562319d85769e3f626da79ef49369e18ea75a7862482022ab4f1fb132d3c5c948b4f1ee53cd3d829cb34f080934d3c7a24934f6aa738d3c783ca34f093930d3d9524834f0a3f3f53c5ab4bd4f0c753753c5db49d4f17113b53c2f34ad4f6cb33353c24348d4f0c4f3d53cd994b54f08c506e75aa9e18024aa78b929ca9e121a52a7865698a9e2eda42a785e69f29e6cca5ca786e79b29e118a4ca786279d29e3c7254a7b2a49929e147e44a78fda9e29e14aa58a785209a29e2e5248a7854c9c29e2e8250a7866082cd2c14f1fb12053c30b4fe4f08890b9a57c9e3f626f278f7193c9efe8e7727842295c9e188a6727852291c9e2c8a7b278f1b96c9e195e6b27855792c9e10de73278bb894c9e15e26327868990c9e844e7d27abe39749e2f1a6d27a4939349eb24e75278f7b9549e4ce6652792a99149e129279278f829c71ab24f17053493c5d24ddf54927856e9c49ec93251278bd79849ef44e412786019f89e3dee5e278f419b89e2e0a4e2784439d89e2cd656278fed9989e4aa6462784a49bbeaf44f17252d13c5ebcd44f0c032513c7a0ce44f297d2913c221cc44f0a6d20955089e18027c2785769709e3c726c27849c9309e191e74278f7b9509e5216642798809109e160e78278b839609e2f56682784359209e14b6702786fd9409e2f36602784ac9009e1a527fc7859497f1e14826fc786ce93f1e2dd277c7850189242af8f60c733e3c25248f8f1f053de3c5934b78f654935e3c5ebc978f45c739e3d571ca78f0c0331e3c7a0c878f08873ee3c59acbb8f1efb36e3c7cb412d94dc784919d71eefa25888aae3dc71ccb8f6efb0f7b5171e18da79c7b77d9671e3dee69c794be9271e180671c7a3639471e169e61c784619071e48767ec78f3997b1e2ee66ec78f1993b1e156676c78fe595b1e2d5666c785559812a8d8f0c013d63dd31cb58f1f293563c260c958f17073963c7c1ca58f086b3163c29ac858f09eb3e63d43ecb98f0a9b3663c20c4998f1f41054c5d31e15da54c786ce9931e1bf644c78bd59e31e3dd658c78bad9a31e190e48c784e19c31e48ba50c78b94829e2c18f17252063c99cc3dc97f478fd897d1e3dc66f47a04393d1e3d9a774784e695d1e1b9a674786db91d1e3c3e7b478fb896d1e968e6b4791f9825b2968f0c0139a3c5c94a68f724731a3c78e4868f09393ea3c5e3cba8f0c0f36a3ca42c9a8f31013aa3c2c1caa8f170732a3c7c1c8a8f08873ca3c5eacb28f086b34a3c29ac928f166b38a3c296ca28f0dfb30a3c33ac828f16bb3f23c2a6cbc8f1efb3723c5cd49c8f176d3b23c7844ac8f0a653323c29048c8f36a13d23c2da4b48f0b213523c7c64948f16590bec5c91e3f6252478f719891e2c9a4247b0359f11e3e9a5c478f669b11e139a4c4786e69d11e1b6e5447850f9911eca9244478fef9e11ee50e4b86ac23c2c04d08f1e3104b85211e12e2704784e882ec2a08f0c013023c7da4808f0c993fc3c5c843ff15f8784de9be1e56d64f879c759de1e2e665787863999e1e1a1647878b859ee1e17165b8784d59ae1e60666186a5c3c5c94e70f0aed29c3c240cc70f1e8321c3c2c1cfb0f08872ec3c5eacdb0f166b26c3c7a6ceb0f0a5b2ac3c36eccb0f1efb22c3c7a64f30f58872cc3c7ed4d30f176d24c3c9664e30f0a6528c3c34f43fb161878bd89061e2dc67e87934d97a1e2cc66e878f3193a1e4c6676878f9295a1e3f8a6687841291a1e12e27a8794a196a1e14266a87860892a1e11b23d7eb943c3004a50f290b3143c2c1c850f17073e43c5eacb90f086b3643c2eac990f0dbb3a43c5aeca90f17353243c7844890f588705205e21e11ba0d9cac43c240cd10f0d91063a5221ebe0e7087842f9421e2cbe60878f579021ec0d67f078bc69f30abe0f57073783c7d349e0f086f3b83c22fceff55707860099c1e15da4707b3039ec1e3c725b07849c9ac1eb20e4b07864e9cc1e153a53079cf998c1e3c1e430786279f41e160e5d078f839b41e2f564d0785359d41e17565507854d9941e6272450793089e41e9f9a0a98ac83dc41cd20f0aaf2483c787ceff57107bf039441e3c6e610786479041eec0e1ef6bf03de78cbc0f77fb3703c303c9c0f178f3b03ca42cac0f1e4d26035981e3e0a4607a5039e81e3c6e5a0786db9a81e14ee77faa503c5d24e40f7c072903c2abcc40f1e1f2103c227ceff57c07b4039701e3c9a6c0784c19301e160e7407ae5d87c1aa80f32d33203de3c4880f31013c03c9844b00f0c1927365a01eaff64807affd9c01e6ce65007ae1a9801eeff640079cf99ffee3c9a64baaffdc32bcdff70a1f27fdc5c7ceff71e4d3e6155fee2e4a67fb853291fee1aca7bfb8f2696fee9ef66bfba5bd92feeb6f673fb8fd894fee15da63fb8f7190fee93f67dfb8f66977ee139a6dfb86e6937ee12da75fba9bd957ee19f6)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e335bbc5ffc96ef095539bbd0adca6ef66b731bbd36dc86ef0d7f3ebbc26f4baef0a0336bbc7a0c9aef0b073abbc5c1caaef088732bbc5eac8aef086b3cbbc59acb2ef0bab34bbc37ac92ef167b38bbc781ca2ef084730bbc286c82ef16bb3f3bc7f6cbcef6549373bc20fc9cef6c773b3bd49dcacef1e93333bdecdc8cef09493d3bc5934b4ef0c55353bd41dc94ef0da3393bc2ba4167952778b92989de3dc642778b499f1def66e5c778532976dad8ef1725263bc7d94e8ef08652a3bd0edcc8ef1e93223bc5b8cf0ef17ff2c3bc5d24d0ef164d243bc3154e0ef57b7283bc24bcc0ef67d7203bdf2acff6f67372fdbc36c4df6f0a1327dbc2cc4ef6f3d2704d555ede180267b78fd891ede1b467bb7859e96ede3dd26bb78b7c92ede148273b786c694edeb5ce63b786d682022876f1ee33edbc5a4cbb6f09ad36dbc7a8cfb454db78b929d6de2ffe55b7a4db996de3d0a45b785429e6de139e59b784979a6de2e927236a4dbc260ce36f1f0728dbc29acc36f1787346b506de18027eb78fd897ade42926eb7841c93ade101276b786c895adeb5ce0a40b35bc5ffc8d6f08053d5bc5c14b56f0c05355bc7814956f0d7f395bc24bca56f09cf315bd8b24a14142b78bff9f2de2f1a5cb7a91b9b2de13064cb785839d2de3e0e54b78bd5992de14d644b78f039e2de16f658b78bc39a2deee6e48b784029c2de2e0a50b78602982de3c0a40b786bf9fcde125e5f3784e79bcde15464f37856187d8aee6f73370ba655cde3f5217e8b39bc7b4c8e6f0a230b315ecde2e4a5b37b4ab87b92d66f1e33259bc7dcc50d573378bff94cde2e926337a19290cde107e7d378601954daba6f1725369bc79149a6f1e653a9bc359492d95537b31b994de2ffe453786519e4de18aa59378fb19a4de167a493785619c4de3f52513784e7984de487641378f399f8de16e65e378f199b8de11664e378fe59d8de14165637b22085fa2cc6f1725231bc5ffcf46f1e852d1bc2a14d46f09cf251bc24bce46f67d7121d548de3dc662378bff908de160a7c37a21b970de10066c378601930de2d267437841f950de108e6437a0fa93a52886f1ee33c1bc7a0cb06f0b07341bc5eac906f1e07381bc211ca06f1693301bc314c806f45d729eb5ff5e17625fd786d89bf5e3da24fd786e89df5e126257d785988e602cfaf1e7323ebc2dccf7af1e332debc22ccd7af1fcb25ebc282ce7af64412bcd54f5e2ffe63d786bf90f5eca927dd784de9775e5b1e6dd78f519375e107e75d798f19575e18aa65d78fd482cf28baf17ff3cebc5c8cb3af3d8f34ebdf68c93af09ad38ebd0c94107d51d78bc69875e169a41d78f6b9fb5e2e925ed785829bb5ed6561eb0a76bc7ec4edaf1ee32b6bc2e14cdaf0c45236bc5914f5af0d172d6bc32bcd5af086f256bc25bce5af0cef296bd089cc5af0c8f216bc7bdcf9af50d72e6bd235cd9af41f5266bc5ebce9af0c032a6bc7a0cc9af1f07226bc29acf1af17872c6bc2534d1af0ca306715235e3d5e70d7a7ab9835aa1af41670f775835e140640d78f419fd5e160e5f578bd59bd5e14b62490a7abc2bb4eeaf163d2babc24f4ceaf1e8323abc7c1cf6af08872dabc29acd6af166b25abc5e1ce6af1fdb29abc954cc6af094921abc2c14faaf1e4d2eabc338cdaaf73fb0f775355e3cea7557ace89555e9fc26557b3789155e19461eeebcabd059c10fd5957934e83002d2af1fb124abc5c94e2af1ee328abc5ffcc2af098320abc2c1cfcaf17072f2bc5eacdcaf086b272bc2eacecaf0deb2b2bc7a6cccaf0a5b232bc256cf4af1f3b2d2bc36ecd4af0847252bc286ce4af0b1b292bc5e6cc4af1f5b212bc28ecf8af16bb2e2bc2a1cd8af0d47262bd4c5ce8af0c5f2a2bdbe5cc8af1e39222bc24e4f0af1f8f2c2bc283cd0af0925242bc3494e0af6991282bc2024c0af1693202bc34a4ff2f162d2fcbc24446ca96f978fd893e5e15da77978bff95e5e852e6797850791e5ebb2e7b97840496e5e2c926b97862492e5e109a7397b24c94e5e107e6397860190e5e14ea7d97869e9aa5abb2f0c0136cbc7b8c9b2f17ff3acbdba5cab2f169332cbc58b48b2f5ae73ccbc2904b32f365534cbc33a4932f091138cbc3264a32f1e9930cbc2c84832f65493f4bc20fcbd2f0c03041c5ba5e3dc64e978bff9da5e11a65697866999a5e109a4697b24c9ea5e107e5a978bb49aa5e6a7a1f18a54bc3004e52f0ce9294bc2cf4c52f08a1064c50a5e3f627c978b929725e3dc66c978b829325e137a749790f19525e101264979aa09125e180278978bff9625e2c5a6897ad739225e148270978fe09425e7e2660978b999025e18e67f17847997c5e50d66f179b2a93c5e2fc27717848895c5e3ca26717862891c5e3d327b178f3a96c5e2e226b17841f92c5e180673178b74820e2a62f1fb1318bc5c94862f1ee33e8bdef14ba2f3d8f368bc5a4c9a2f63a73a8bc3004aa2f162d328bd6b9c8a2f08533c8bc2904b22f0a03348bdd4ac922f16e9388bc5ae4a22f5617308bc20d4822f0d913f0bc20e4bc2f1e99370bc24449c2f17593b0bdbf342d1156178fd89985ec05646178b9a9e85e1b525a178f849a85e18f20bc2a50bc2bb4e42f1ee3290bd6e74c42f0983210bc2c1cf82f17072e0bc7c1cd82f17ab260bc21ace82f0a6b2a0bc2eacc82f0deb220bc7a6cf02f0a5b2c0bc7cecd02f087b240bc59ece02f0dfb280bc7a1cc02f0ceb200bc286cffcf16bb2ff3c351cdfcf0b3b27f3c3674efcf0b9d2bf3db59ccfcf59e723f3c2c54f7cf3d8f2df3d2f9c2d256be7989c9fd3297cf0c0139f3c7ec4a7cf21e331f3c202487cf162d3ef3d6b9cbbcf08b536f3c24d49bcf0a413af3c2444abcf083532f3c7e548bcf1e993cf3d139c3da959e786009a79e3f6249e78b929c79e3dc651e78bff9879e18be41e7a5b39fb9e109a5ee7bdb39bb9e2c264ee7bfb39db9e141e56e78b8299b9ed5ce46e785209eb9ec74e5ae78b169588ad5cf1fb12573c5ffce5cf0a552973da39cc5cf08092173c58b4f9cf08532e73c790cd9cf) (ReplayFast.packedGroup 6 0x416f86bf9f9be137a5e6f98f19b9be3f52578ea737c7ec4ecdf17252b37c7b8cccdf16832337c2c1cf4df17072d37c5eacd4df086b2537c2eace4df0deb2937c586cc4df0dbb2137c211cf8df17472e37c5e6cd8df67af2637c2024e8df1e892a37c2e44c8df09252237dfebcf0df17592c37c3594d0df1ec52437c5a4ce0df17ad2837c29d4c0df0ad32037c32343c917faf860097ebe2fc26faf8f0893ebe18a277af852095ebe3f821690b3d7c5c948f5f16c53dd7c24442eb15bafa6d79aebe19da4baf8bff9cebe143a53afb22098ebe3cba43af84819f6be107e5dafa7f09b6be3cea08d4a6d7c5ffce35d75af8676956be2ffe65af84cc916bee55e79afa797966bea35e69af8414926be143a71aface891abaa35f56af30d7ca1ac835f1f733f57c23ccbd5f1e333757c5ccc9d5f1ff33b57c30ace74556af8bff99abef55e46af8481820faf55f59d12d57c79d4d55f64412557dfae45dfd72af8b9294abe19da62af857690abe3dc67caf8bff972be2da66caf8419932be2fa674af86e9952be1afe64af8b49912be137a78af8523962be699e68af8535922be3cc670af8bfd942befc9e60af86ce902be3fd27f2f85ce97cbe3fe66f2f9099828729e5f08013b97c5c94ae5f0ced3397c5ffc8e5f7dcf3d97c35fcb65f662f3597c2f24965f08293997c5f24a65f1fc93197c2874865f09cf3e97c58acba5f0ab33697c32cc9a5f0b013a97c7f04aa5f0b393297de4bc8a5f3ed1138b5e4be1802592f85769a4be3d06492f85839c4be2e0e512f8bd5984be10d6412f85d59f8be1bf65e2f85039b8be14824e2f86ce9d8be3e2a562f8b6183372cc5f17252317c7b8cf45f17ff2d17ddf3cd45f1fe92517c2fa4e45f173d2917d9104c45f1fa92117d6744f85f083f2e17c2ce4d85f1e832617d6e74e85f0b072a17c5c1cc85f17ab2217c21acf05f0bab2c17c37acd05f1e9b2417c296ce05f0a1b2817c5aecc05f1e992017c7f64ff9f1fa52fe7c2994df9f0d2527e7d06dc2d2577cf867695f3e15da67cf8ff991f3e3c667bcf8fe596f3e143a6bcf85ce92f3e1b3a73cf86fd94f3e2f5663cf858390f3e68b61682bee7c5c94bb9f0ced36e7c2bb49b9f17a33ae7c26f4ab9f38eb32e7cd33c8b9f17333ce7c26acb39f0b3934e7cc0cc939f1e6338e7df93ca39f1fe930e7c7fcc839f1e333f67c7f2cbd9f0a1d3767c2e749d9f0d9d3b67c8dec9ca556cf840099b3e2f6246cf86769eb3e15da5acf8b719ab3e2ffe4acf856e9cb3e2c3a52cfb68798b3e2e7a42cf861e9f33e2f7a5ccf8fde9b33e2fba4ccf86bf9d33e18be54cfb1529933e107e44cfb2279e33e50d658cfb6279a33e71d648cf9a679c33eabee50cf8b999833e3de640cf84859fd3e1a165f4f85c59bd3e13564f4f8b4c9dd3e6066574f8b3199d3e3cc6474fbf279ed3e3fd25b4f8ff99ad3e2c164b4f96c79cd3e3c66534f855998d3e2ca6434f8f299f53e2c665d4f8fe59b53e3c964d4f8bd29d53e143a554f85a29953e18ba454f852e9e53e12e2594f8fcc9a53edc76494f8baa9c53e11aa514f84289853e1602414f8f1082e22fc9f08012f27c33b4dc9f08292727c7f24ec9f0a1d2b27c7f2ccc9f162b2327c78ccf49f0ab32d27c7fccd49f084b2527c32cce49f17e92927c2c04c49f09212127c5d54f89f09f52e27c2fd4ddb56c4f8b929313e2ffe744f8fc79513e2e72578eb227c33b4889f08f33c27cfeacb09f544b3427c5ccc909f165d1c355c13e3fe6504f85059813e5b1e404f8f199fe3e11665f8f8f699be3e3f964f8f8b559de3e1956502aabc7c5ec4cf1f1fb123c7c5c94f71f0ced2dc7c5b8cd71f5c8f25c7c5a0ce71f0b0729c7c5c1cc71f17ab21c7c21acfb1f0deb2ec7c296cdb1f179b26c7c8524eb1f08092ac7c3024cb1f16c522c7c2444f31f17592cc7c2f24d31f1fe924c7cfeace31f1ff328c7c202cc31f0c0b20c7c282cfd1f2d8f2f47c25c4dd1f1e332747c34cced1f17332b47c22cccd1f09e32347c7b4cf51f0c252d47c7f2cd51f16ab2547c262ce51f0b8b2947c32acc51f17a52147c2874f91f58150fa25723e18026c8f8fd89323e2e4a748f8f719523e2ffe648f8b699123e2cca788f85b29623e2fa6688f86e99223e2d26708f84239423e188e608f85239023e3c8e7f0f8bd597c3e10d66f0f853593c3e12d6770f85cd95c3e2cb6670f863591c3e10367b0f90a496c3e14726b0f840492c3e1b22730f848894c3e1482630f8bac90c3e19527d0f84e79743ebe5656acb687c5c949a1f1ee33a87c5ffcaa1f0a033287dffdc8a1f09553c87dc43cb21f1f8f3487c5ce4921f59f72f7b5c43e2f62510f8b929843e3dc6410f8bff9f83e3f225e0f84cc9b83e2e924e0f859c9d83ebdee560f84199983e2cca460f8be99e83e1ba65a0f86bf9a83e2d264a0f91359c83e71d6520f86239883e2c8e420f8b999f03e10d65c0f8b359b03e18e64c0f8ba59d03e2dd6540f8b2d9903e1b36440fa97c9e03e3d32580f85a29a03e3fb2480f861c9c03efb76500f84b89803e2dd2400f8f4485e42ffef17ff2ffbc317cdfef172527fbc2ce4afed77f78bd58781aafef45f726fb59fde2fa647f786e985a4af7ef0ced2dfbc7dccd7ef08f325fbc78cce7ef173329fbc7fccc7ef084b21fbc30acfbef0a1d2efbd9104dbef63250ff4537de65a675f7ae9b96ddaabef5f8732fbc89ac50d545f78b929e7de3dc659f78be99a7de1ba649f78b499c7de108e51f78bd5987de160e0a82a0fbc321cfdef0d873a7b57bde2ffe6ef78f4193bde160e76f78f8395bde2f5666f7853591bde17567af78f0396bde16766af7be7b92bde2f2a72f7aa7b94bde2e925f76b17bc5f84166942f78ba082cd2f9ef17952e7bc5ffcd9ef78f7267bc29341afd74f7b5c18338aa9ef0d7f327bc353489ef68f706005e3de180258f78bc69a3deffb248f78b6a9c3de2e2a50f78520983de3e4240f7865182cf2feef0885049757dde2ffe6f77b59593dde1762777786d895dde17a2677784e891ddeefae7b77a53b824bab6ef)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x527f86ce989fe106a427f85ce9f1fe162a5c7f859a9b1fe126a4c7f850e9d1fe2fc2547f8644991fe2c56447f86289e1fe1a22587f85599a1fe1122487f8b209c1fe19660b00a83fc3004c0ff1fb1203fc2bb4ff7f1ee32fdfc7e44df7f5b9d27dfc260cef7f16932bdfc2c1ccf7f170723dfc5eacf77f086b2ddfc7cecd77f0dfb25dfc33ace77f0a0729dfc20d4c77f0d9d21dfcb3acfb7f537b2edfc2c54db7f0c8926dfc2e4ceb7f0d112adfc5b0419b965bf8676916fe15da79bfa49f966fef13e69bf8b41926fe160e71bf8b83946fe3e0e61bf8bd5906fe10d67ebf853597afe3d366ebf852d93afe3e7676bf86fd95afe2d7666bf847d91afe140e7abf854d96afe3d326abf86ce92afe6f0272bf85ce94afe162a62bf850e90afe3f967cbf8615972fe3c666cbf8b99932fe10e674bf8ff9952fe169664bf8f15912fe11e678bf9435962fe2e4a68bf85ff922fe8e7e70bf866e942fe179260bf8ff4902fe17d27f3f86de97cfe3f526f3f8bd193cfe3fb2773f8fd295cfe10ca673f85329285a8e7f1fb13d9fc7b8cb67f433f359fc20d4967f2ceb399fd4deca67f0c89319fc2e4c3c59433f8b929f4fe3dc65d3f865a9b4fefb764d3f93659d4fe1a4a553f8bf0994fe2d26453f85c9822d2f27f7cdf2c9fdb8fcd27f789f249fc211ce27f0a47289fc5eacc27f0a6b209fc2c1cfc7f17fb2f1fcde0415056e3f8fd8938fe2e4a763f8676958fe15da663f8f71918fe2d067a3f8583968fe2e0e6a3f8f83928fe2f56723f8435948fe14d6623f85d5908fe1bd67c3f8b0d970fe3e366c3f852d930fe3e76743f86dd950fe1bf6643f8423910fe2e8e783f8bcd960fe2d76683f859d920fe1b3a703f9bc0940fe173a603f858a900fe143a7fdf8fe597f7e18566fdf8f1993f7e2e6677df843995f7e3fe667df847991f7e50d67bdfa76f96f7ecf5e6bdf840492f7e124a73dfb4ef94f7e2eb263df859a90f7e1aca7ddf8f629777e106a6ddf8b499377e2f5a75df85c89577e429265df85699177e571a79df8f249677e3df209e8b4efc300493bf17e138efc7844a3bf0c5130efc290483bf17113f6fc28e4bdbf0da1376fc7c843da94edf86009db7e179256df8b5499b7e17d246df85209eb7e3f525adfb4f79ab7e106a4adf96759cb7e2fc252df8b2c98b7e18a242df8b88820e2f9bf465f2e6fc2f24d9bf0c01266fc5c94e9bf16e32a6fc7b8cc9bf17ff226fc7d64f1bf09032c6fc780cd1bf4e5f246fde47ce1bf173d286fcde04c1bf08fd206fc37ecfebf17fb2fafc201cdebf0d7f27afc5eaceebf0a6b2bafc25accebf0b9b23afc291cf6bf1e6b2dafdc13cd6bf169325afc5fa4e6bf1e9329afc7b14c6bf175921afc7844fabf0a412eafc7f04dabf3f1326afc5ccceabf09ab2aafcc0cccabf0a1322afdc57cf2bf172b2cafdf2acd2bf1e3324afc2fcc12d1715f8f319457e2cc6615fb39b9057e915a7e5f84b49797e10566e5f869985fca9cbf17253b2fc2bb4acbf17d3332fd1c7cf13d465f8b929e97e19da5a5f85769a97e17fe4a5f8bff9c97e953e525f86ce9897e6f02425f85ce9f17e162a5c5f850e9b17e3f964c5f84159d17e1856545f8f199917e1a66445f8b999e17e10e6585f8ff99a17e3c56485f8b959c17e2fe6505f84799817e1356405f8ff49fe7e17d25f9f86de9be7e50d64f9f8fd49de7ed13e579f855499e7e2d52479f84e79ee7ed33e5b9f8b329ae7ef13e4b9f84239ce7e188e539f8b2398e7e2f56439f84359f67e2cd65d9f855d9b67e2cb64d9f865d9d67e1206559f841a9967e166a459f8bf09e67e2cb2599f92d583142d33f0c0124cfd6e74e33f290b28cfc2c1cc33f17ab20cfc2eacfd3f0a412f4fc7f04dd3f16e3274fc7b8ced3f1f592b4fc780ccd3f0969234fc5a4cf53f1e932d4fc284cd53f0a232dcd52a7e2ffe729f86fd94a7e2ff6629f8bd590a7e14d67c9f85839727e148e6c9fbc4f9327e5216749f8b9e9527e11fa649f8ff49127ee09e0d7ebc4fc5c94b13f67f70f715a27e2e4a489f85769c27e3dc6509f8fe59827e3c66409f8ff99fc7e3fd25f1f8b9e9bc7e12064f1f8f019dc7ef23e571f8be999c7e2d26471f84239ec7e148e5b1f8b239ac7e2f564b1f85359cc7e2cd6531f85cd98c7e1576431f8fbd9f47e2ff65d1f865d9b47ecf5e4d1f86ce9d47e106a551f858a9947e3c5a0934a28fc22841ba9791f85769647e3dc6691fadce9247e5216711f8b499447e160e611f8b839047e2f567e1f84359787e3e766e1f86fd9387e140e761f841a9587e1b3a661fa9bd9187e162a7a1f85c983372b43f1725350fc5ffc943f0955390fdd6bca43f1f8f310fc5ce4843f44ef3e0fca1acb83f64ef360fdc07c983f4daf3a0fd9104a83f1fe9320fc7fcc883f0c0b3c0fc78ccb03f1733340fc58cc903f61c123575c07e1802501f86769807e15da401f8bff9ffbecdde5fef85839bfbe2e0e4fefa9779dfbe2f5657ef843599fbe175647ef86f59efbe14b65bef86fd9afbe108e4bef8b5d9cfbe1b3a53ef85ce98fbe2d5243ef846e9f7be143a5def85209b7be3f964deface89d7be3c6655ef841f997be3fe645ef85f49e7be3f5269eeacf7c5a8c3ec569ef8fd8927be2e4a71ef8f71947be1b2261ef90a4907be14727eef841c97bbe10126eef869293bbe2cb276ef8b4995bbe2c5a08b4b377c5c948ddf0ced3d77c5a0cb5df0a833577c20cc95df173d3977d02bc46f552ef867698bbe15da42ef8bff9f3be160e5cef8bd59b3be1bf64cef86ce9d3be173a54efaeb782872c9df0bc937b7513be100278ef8fb9963be11e668efbdfb923be3c6670ef8b99943be3fe660ef8615903bec8827f6f9f8997dbe124217e8b7b7c5c949edf0ced3bb7c2bb4aedf5baf33b7df5bc8edf0a1d3db7c2e74b6df0d9d35b7c37ec96df17ab39b7c2c1ca6df168331b7c2a0c86df083311bd5f5be2ffe5d6f8fe59b5be10564d6face89d5be3c66556f8699995be107e456f84399e5be3fe6596f8fd99a5be3eb2496f8b929c5be2ffe516fa737985be1066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf417fa0c99cd7e835b9d7aa077d0618069f418f41bbd06160eaf418bd5b3d063c0e8f41862abdd061946b7418bb482cf3ae8355c5067665d063ceafb40f3a0c5ffd4e83167563a0c2dd50e83083f7da0ca0ed9681bb418b19b6d0616669b418f19bad062e66ab4184399bae396830c4d3a1562d063dc6f3418bffacd061bf6d3418bfda4d062f56e3418535a8d061b0ec3418523a0d0619c6fd418571af5063e46dd418b49a75061586c180f6a0ccb4d5a83267366a0d6e751a8331017aa0c30056a831fb16aa0c5c952a830aed72a0c7b8d4a83098362a0c2c1d0a8317077ca0c5ead7283086b6ca0c37ed328316bb74a0c23ed52830a0764a0c36751283ae4178a0c7c6562830a9968a0c7c8522830a4170a0c7c554283174160a0c3375028308b57f20c330d7c8316936f20c78b53c8317097720c2a245d41ae418400b390618028e418bffbd9061792b6418594b5906115296418f94b99063f1ea6418520b1906139e86418fe0be9064876ba418be8b69063ce69a4184b9ba9063c66aa418699b29062c668a418b59bc9061602b2418408b4906122a0b40c920c37ec4411e2419849a89061122c2418439a09063c66fc4184a5af1061a96dc41a6d685ad338830aed7620c7b8d5883345b6620d6e7518836f997a20c3675688309836a20c7c1d28830a6b7220c5e1d48830ce36220c2b8d08830cc37c20c7c8c2d25b841d420b61062fd29841c3c0ba106d66e1ff2d420c3005908317254420c5ffde0831fa95820c59a5a083092f4820c2895c0830b395020c240d808309834020c2c1dff0317075fc0c5eadbf03086b4fc0c2eaddf031e9b57c0c296d9f03179b47c0c5aedef0308fb5bc0c281daf031fd94bc0c28e5cf031e9953c0c36458f03e481052061e062e4afb818bf4aee063fe6db818605a6e061416eb818f19aae062e66cb818459a2e062c66f3818bd9ace063ee6d3818639a4e0616e6e381859cb0e03470316d104b870e06100283818600bf6062f62bd818bffb760613069d818583bb6062e0ead818bd5b360610d68d8185d5bd6062f36b5818b5db560611f695818503b96070302a5818fc7b1607c3028581866ebe6072302b9818f54b6606148299818fe0ba6061602a9818408b260618a2898185d8bc6061b62b1818b68b460613120970c8c0c5ffd8301e1818bffa86062d86c181921d8273b030308017f40c30057d03e4816f40c29053d031fc17740c2c055d0317ff6740c7d651d0309037b40d39bd6d030aa96b40c273d2d030dd105d879a061802a6818b92b1a0615da86818bffbea0612aaba81f280b6a063f1e9a818b9cbaa071e02aa8184c1b2a06160e8a818b83bca063e0eb2818bd5b4a0610d692818535b8a061756a28186fdb0a062f3682818b5dbf20611f6bc818503b720616769c8186cebb206162aac81ec40b32061afe8c81f240bd2061482b48186a6b520618029481a28f9ebd3c90316a95240c784589030cdd4240d9ebdf10308b55c40c330c3c59d8818676a6206117ae881c840aa2062fd2c8818ff4a22061bbaf0818f34ac206aa4ad081bf12a820321031ff37040dd8adc601a0818400b020617928081866ebfc063c86bf018531b7c062e569f018f19bbc062c66af018580b3c063c820bb0c780c5c95ee030aed5b80c5ffdae0316d34b80c20cdce03789f5380c35fd8e0308474380c291df603493f5d80c22f5b60317ab4d80c29add6030c075580c5fed96030d9d4580c2c55e603e3015980c7fa5a6030bc94980c240c9cbde3018b71a8c062ffec3018ff9a0c061416fd018f19af4061166dd018b55a74061956ed018b31ab4063cc6cd018411a34063c86f5018509ad40619bad50185a1a5406155209cef280c7ec54a0317256280c2bb50a0317ff7c80c2665720317496c80c7d6532030b397480fa805520308336480c5995120317d37880de27d62030d7f6880c211d22030c477080c291d420316476080ce3ad020317ab7f00c21ad7c030a6b6f00c59ad3c0317337700c2aed5c031f7b6700c596d1c0317fb7b00c366d6c030cbb6b00c31cd2c03174b7300c36754c031e996300c2c550c037dbb7d00c20d574030b356d00c24d534030c890f167a80615daaa018b71b28062ffe8a01adcebc8061306b2018583b48062e0e92018f83b88062f56a2018435b080614d6820185d5bf0063d36bc01852db70063e769c0186fdbb0062d76ac01847db3006140e8c01859dbd0063d32b40186ceb5006162a9401b1ffb9006f7fea401b37fb10063c6684018f05be0063f96b8018b55b60062d329801a3ffba0061afea8019c75b2006796688019819bc0062e66b0018bf4b40061a1690018505b80061166a0018655b00062cc680018f319fffe10465fff8f219bffe14264fff866e9dffe2e8a57ff84c999ffe17921798a3ffd7bfcfbfd7bff8b9296ffe2ffe6bff8fd492ffe2cd273ff8fec94ffe144a092eb1ffc780c87ff0903283f5f7fe10025dff86009b7fecdfe4dff85f49d7fe3c6655ff8605997fe141645ff8b199e7fe2e6659ff84599a7fe16e649ff86a69c7fef5ea51ff86ea987fe114241ff85209fbfe2c82299aaf7fc5ffcddff0bc9277fc5f24edff0cdd2b7fc5b0c139d66ff843991bfe3fe67aff85a596bfe8e7e6aff85f492bfe17920cdcb97fc5c94a5ff17ff317fd687c85ff0c5f3e7fc2ce4b9ff16e3367fc7b8c99ff17ff3a7fde4fca9ff1f8f327fd96fc89ff09033c7fc780cb1ff083f347fdd5fc91ff507f387fc5cf4a1ff3781307fc23f481ff34cf3fbfc5fecbeff0d7f37bfc29ac9eff38eb3bbfc291caeff173333bfc5a4c8eff09ab3dbfc7a4cb6ff303335bfc284c96ff1e6339bfc598ca6ff6b2b31bfd38ec86ff48ad3ebfc308cbaff0a2b36bfc5bd49aff08b306655d5fe1002557f8fd8995fe2e4a457f86769e5fe15da597f8bff9a5fe3f22497f84199c5fef13e517f86bf985fe108e417f85239f9fe2c8e5e7f91359b9fe71d64e7f8bd59d9fe14d6567f8b35999fe50d6467f8b999e9fe11d65a7f855d9a9fe2ff64a7f865d9c9fe18e6) (ReplayFast.packedGroup 6 0xd876db0d655d36c317ab75b0c2ead56c31e0765b0d2a5c14818b6186fdbcd8617f6b3618bfdb4d86100e93618bd5b8d8610d6a3618535b0d8612d68361844dbf5862cb6bd6184cdb75863cd69d619da9bb5861802ad618b92b3586144a8d6186b4bd5863e32b561acabb5586125295618520b95863d324aa8d2b0c33b58ac317ff42b0c2e75f2c30a1d5cb0c5a55b2c30a054cb0c2415d2c3092f54b0c273d92c30d6944b0c7ca5e2c316c358b0c7c65a2c30c9b48b0c5a6dc2c3086b50b0c59ad82c30a0740b0c7e1dfcc30cdd5f30d4285bcc316154f30c5e341aa9ee618bffab9866202ce619969a398774c2f66184c1ad9863e0ed6618535a59862f0ee6618502a9986125ec6618482a1986139efa618b61967bb74c317ff6d30fa98534c30a0504977a9861802aa618bffb298768c28a618551bc98611d2b2618f8cb4986b2ae9261864cb89861306a2618520b0986160e82618f83bf1862e42bc618bd5b718614d69c618482bb18619b6ac618bc3b3186139e8c618bfcbd1862f721f62da30d7e6415d9d4618bffa518611eae4619880a918665a6c461989ca1186140af8618482ae186125ed8619da98273b30c317ff7430c2c14141da8618b92b21861672886185018320be0c30c015830c5c95a0c30aed4830c7b8dc0c317ff5030c5d2580c3e6a14030c317dff4308f55fd0e5685bf4317654fd0c2195df43098557d0c283d9f43093947d0c260def430b075bd0c5c1daf431f074bd0c5eadcf43086b53d0c29ad8f430bab43d0c7cedf7430dfb5dd0c211db74316bb4dd0c281dd7430b3b55d0fd6859743161d45d0c2c55e743aea159d0c5e35a7437af549d0f5205c7430dd551d0c2905874308c141d0c5d05fb430cdd5ed0c2cd5bb430d634ed0c330ddb43083556d0c7ad59b43169346d0c580c7dc5f5a18576ad6861b3ad5a1850197bdb2b43172572d0c5ffd4b43cea162d0c283d0b4309397cd0c2ce573430aed6cd0fc6853343161d74d0d5b3d53435ef764d0c5e35134322d319457c68615dab1a18f71b4686b73a91a184c1b8686160ea1a18f83b06862f5681a18535bfa861bf6bea18bc3b7a861b3a9ea1d750bba862f1aa440d750f9a04e5fdcea18b92a3a8615daf6a18f9cada866202d6a19969a5a86d7ce67ccf350c5c954d4317ff6350c25550d438bc17d50c58e575431e396d50c24e535430aa57550c7e3d55430a0f6550c26151543fca17950f8a85da81b2a18583b4a868de292a18bd5a4903c54317ff5150c59d585430b754150fb284107dfca18fc8b328379430a996e50d3f3419319ca185b482903d9431f915650fa28599430a034650c5da5e9430c835a50c2c1da9431f074a50c5eadc9430a6b5250c781d89431f6b4250c2a6df1430c995c50d655db14308e14c50c328c952de8a18400aa28619dac8a18576a22871c42f0a18bc6ac2872642d0a186cea4286173ae0a18594a82870842c0a1dd90a02863ce6ff2185b9afc863c66df218459a7c862c66ef2184a5abc861a96cf218fe5a3c862c96f721a6d6adc86143ad7218b4aa5c861aaae7218faaa9c862dbac7218b5aa1c861122fb21848a82c03764317ff6d90c2ec536430db17590c5f4556430bd16590c2745164309cf7990ddf5d664316c36990d67bc125d93218600b8c862e4aa3218f71b0c862ffe832186fdbf4862ff6bd218403b74862f569d218535bb48612d6ad218583b3486128e8d218523bd4863cd6b5218641b54863c069521a9e8b94862d26a52185e4b14861a5285218494be4863d8ab9218520b6486139e99218fe0ba4864876a9218400b24863ce6892184b9bc4863c66b1218699b44862c6691218fa5b84861516a1218b65b04861602812186e8bf8861772be218f21b788610a69e2185e6bb886121aae21848ab38862dea080cc710c2bb5ec4317ff5b10e7f05ac431e734b10c25cdcc430b735310c78cd8c430d334310c22cdf4431fcb5d10c37cdb4430a8b4d10c592dd443bc215510c367594430dfb4510c5eade4430b075910c361da4430c834910c2b8dc44353d15110c790d84430bc94110c24a5f843409904e76f08619dadc218bffa7086173aec218594ab086143acc218b4aa30870842f4218571ad0863c86d4218b61a5086139ee4218626a90862fa2c421aef183553084317257c10c7b8d70430d876c10c2e1d304317877410c7e1d504317ab6410c21ad10430a6b7810c59ad604308476810c5e6d20431f077010c5a6d40430c836010c7c6500431e037fe0c27657f8316936fe0c7b1412b19fc18b92bbf0615daafc18f71b3f0716828fc186cebdf061652b7c1dd60b5f06190697c1a204b9f063c06a7c18b49b1f06198687c18f62bef0615c6bbc185c3b6f0610d69bc18bcdbaf06140eabc18bacb2f062c6a0cdcc5e0c5ffde783c8c159e0c283da783f2c149e0cd16dc783a74151e0c5c95878317ff41e0f5705fb830a855ee0c7a15bb83092f4ee0c273ddb83243b56e0c2dcd9b8367d746e0c22cdeb830cbd5ae0c59a4583dd5c18bffa57074b82e5c1cba0820fb4b830aed62e0c32d50b8309837ce0c2c1d73831f076ce0c5ead33830a6b74e0c2ead53830dfb64e0c5e1d13830d9d78e0e71056383080168e0c300523830aed70e0c5ffd4383178d60e0dcbfd03830cbd7f60ee1057d83175d6f60c7c553d831f637760c29055d831fc16760c5a8d1d83092f7b60c59a56d8317e96b60c7fcd2d830a0b7360c78cd4d8308b36360c58cd0d830b737d60d466c1601bac18f71b6b06160e9ac18f83bab062f56aac18535b2b06108ee440c560c330c2d25f2c18576acb0615bad2c18b0ea4b061406e2c19a2da8b062ffec2c1ae9ba0b069beefcc18b3aaf30616eadcc1841fa7306b3a2ecc1b941ab30683eaccc1b220a33062e66f4c18fc7ad30618e6d4c1b0e0a53063ca2e4c18b19a93061906c4c18bf0a13063c66f8c18b83ae3063fe6d8c18435a63063fd2e8c18bcdaa30617921758e460c5c95118317ff7860c7ce5618309856860f9d05218332d37060cc405418397416060c20fd0183)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a541a8c7e3dfaa30a0f5ea8ed845baa30c5f4ea8eec45daa30b7556a8e52459aa3925146a8fa945eaa30d9d5aa8c2ca5aaa30a994aa8c226dcaa30c9b52a8c2a6d8aa3169b42a8c5eadf2a3086b5ca8c29adb2a3166b4ca8c37add2a3095b54a8c336d92a3087b44a8c59ede2a31e8758a8c211da2a3179b48a8c281dc2a317db50a8c7c1d82a3177b40a8d9ebdfca30c835f28c2025bca31e034f28c2495dca316935728c7b159ca309594728c5d65eca31ee55b28c2765aca316354b28c5e25cca31f895328c33758ca31ec34328c2ae5f4a31ef55d28c5d35b4a309f94d28c2e8c3d19ea518600aa9461bf6ca518403a29462f56f25184b5ac9461136d2518f35af28324a30c017128c5c9544a30aed6128c7b8d04a317ff7e28c2e8578a38e916e28c320d38a31e037628f1e4558a30d9d6628c37ed18a30bfb7a28c5fed68a31ffb6a28c201d28a317ab7228c21ad48a30a6b6228c59ad08a3096b7c28c2e6d70a30c876c28c251d30a353d17428c2b6d50a317eb6428c291d10a30b5b7828c79ad60a3164d6828c24a520a30d297028c306540a316936028c273d00a30ab97fc8c29057f231ec56fc8c5c853f23b79177c8c27e55f23092f67c8d371d1f230bc37bc8dddcc10a5b7918fd8b5e462e4a97918492b9e461bb2a7919595820238f230b2943c8f6e45f7230bab5dc8c5eaca7a1db918600a6e463f62eb918b92aae463dc6cb91a9e8a2e462f56f39186f5ace463e76d391843da4e462cf6e3918423a8e46106ac3918b49a0e463d8afd91b6b3af6471322dd918f8ca76461936ed91854dab6462d36cd918435a364614d6f5918b35ad6462f36d5918beda56462ef6e591b3d7a96462eb2c5918f72a16461012f9918f08ae6462f12d9918fc4a66461482e9918450aa6463deac9918ba685a3313230c0178c8c7b8d63231f2168c8c276523230a4170c8c256543231f1560c8c784503231f9b7f48c316d7d230a6b6f48c25ad3d2316077748c26ed5d230cdd6748c2e4c3e698e918600bda463f62b6918b92b5a4615da96918f71b9a46160ea6918b83b1a463e0e86918bd5bea4610d6ba918535b6a4617569a9186f5baa463e76aa9186fdb2a462f368a918b5dbca46140eb291854db4a46106a929186ceb8a461652a291b3d7b0a463e3282918404bf2463e42bc918492b724614829c918f8abb2463c22ac91866eb32463e6a8c91bf39bd2462eb2b49185c9b524613b2f610ca48c3005c9231fb15248c5c9589230aed4248c7b8df123161d5c48c280db12317694c48ea185d1230b075448c5c1d91231f074448c5eade123086b5848c29ada1230bab4848c37adc1230a5b5048c7ced812308474048c28edfe2316bb5f88c2a6dbe2308354f88c3265de231f195788d655d9e230a414788c2c85ee2308395b88c28e5ae2316594b88c3495ce2309255388c5a4d8e2308094388c58b5f62308950f9a6ec461802db118b92a6c4615daeb119880aac4665a6cb1184c1a2c46160ef3118b83acc46110ed3118bd5a4c4610d6e3118b35a8c461bd6c311852da0c461bf6fd118bcdaf4462d76dd118503a74463fb6ed11dc88ab44615bacd118b0ea3446ba6ef5118501ad4462ed2d511864ca5446b2aee51185d0a94461482c511bd9ba14461642f9118532828e372230c016c88c7ec5322317257488c2bb552231ee36488c367512230b297888c2a65622346f16888d9ebd22231f197088c2e85422309036088c202502231f217f08c24957c230a416f08c7c553c231e117708c22d55c230cdd6708c5d651c230b937b08c3594fc61b6118600b584611ea9611bc78b98466202a6119969b18461a528611989c9a6a3f42317255d08c20cdb423dc114d08c5ffdd423ca112f846a84611529ca0e508c5ffd142308f57908c23f5642392116908c7984141d92118b92b884615daa2118f9cb0846130ab6a0c108c2005f82316615e08c21841601dc118bffa70478dc2ec118b9eab0462f7acc11847ea30464e2ef411867ead04618bed41186fda504617f6e4118bfda9046141ec4118bd5a104610d6f8118535ae0461272d81185cda60461576e8118583aa0462cb6c811845da20462e92f011d6f0ac04668b6d0118b92a40462ffee011c1f0a80470fc2c0118b3aa004616eaffe18f81aff86107edfe1ace8a7f86144aefe18582abf86e506cfe18b99a3f8618e6f7e1b0e0adf862ca2d7e18b19a5f862e22e7e18f19a9f861472c7e18ff995cdb0fc317ff7df0c2c1577c39be16df0cba9c107d9be1865abaf863ceaabe1ace8b2f869fc28be18b4abcf86dc82b3e1841ab4f8616aa93e18b99b8f862c2aa3e18639b0f86c5ee1e50c1f0c2c15fbc317ff5ef0e9785bbc3083f4ef0c2dd5dbc30c4d2d0f6b7862ffecde18497a3786180af5e1df70ad78668b6d5e1d2f0a5786107ee5e185ba8ba9b4bc30ced62f0c5ffd0bc31e757cf0d674573c36e416cf0c287533c3173374f0c31cd53c308f364f0d870513c31e5178f0ca16d63c3163368f0c5f8523c31f8f70f0c78cd43c31ff360f0c7fa503c30bc97f70daae42eb1bee18b92b7b862ffe9ee18b34bbb862fd2aee18ff9b3b8618168ee18f19bdb862e66b6e18b19b5b86c38296e1841fb9b8616eaa6e1859c8ba9b8dc317254370c5ffdf5c3f0615d70c2015b5c316a54d70c7a95d5c398615570c7ce595c3d4614570c317de5c3ee615970c59d5a5c30b754970c20fdc5c3283b5170d674585c34fe14170e9585f9c39a615e70c3005b9c31fb14e70c5c95d9c30ced5670c2bb599c31ee34670c5ffde9c309055a70c273da9c38b614a70c3675c9c30add5270c2a8d89c35d374270c23a5f1c30a1d5c70e3d85b1c350a14c70dfb05d1c3c7615470c361d91c30b874470d655de1c344095870c200da1c317ab4870c21adc1c316935070c2ead81c30deb4070c336dfec30d475fb0c2b0dbec308534fb0c58b5dec30a4157b0c20259ec31625282363d862f1af761eba0add86192ad7618501a5d8750c2e761859ea9d86efee0b06e3b0c30050ec350a17db0dfb0576c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc971e8b8a25c618bef1718526ac5c778e2c6b0e8b8c213522e317ff70b8ef1c542e30a0f60b8d5b3d02e35a1f7f38d1ad57ce3083f6f38c260d3ce30b077738c5c1d5ce391316738c5ead1ce3086b7b38c2ead6ce30deb6b38c7a6d2ce30a5b7338c5e6d4ce3ba716338cc78d0ce31fa97d38c240d9fa1ba718b92b69c62ffe9a718ff9ba9c61416aa718f19b29c611668a718fe5bc9c62d56b2718655b49c6606692718f31b89c62cc6a2718f11b09c6815a82718497bf1c6110a09cede38c5c95b8e316e34e38c5ffdd8e316855638c321598e309cf4638c24bde8e3aab15a38dff5da8e30ca54a38c5f15c8e31e735238c5dcd88e31e334238c2acdf0e316ab5c38c2aadb0e351810509661c62e4ae8718bffaa1c77f62c87184dea21c67c66f0718507ac1c63f96d0718b42a41c6190ae0718f19a81c6139ec0718497a01c63ce6ffb18b269ff5b7f6317256fd8c33b53f6317ff77d8c317d5f630a4d67d8f1ac51f6316857bd8c32156f6309cf6bd8c24bd2f637fd773d8c79cd4f63177363d8c78cd0f630ab37dd8c7d2d77631fcb6dd8c5aad37630aab75d8cc0cd5763f3b165d8c287517631edd13497cec619dab3b1af15b4ec63f3a93b18491b8ec62dea6924d1d8f62c5876316d341d8de27dfb6308475ed8c291dbb6317ab4ed8c29addb63089b56d8c2c1d9b630c6b46d8c5fedeb63f9b15ad8e16c5ab63e5b14ad8c29355d61e5b18bffa96c67c66c5b1ace8afac30b6317ff4a587e6c619dab9b18bffb66c6149a99b1ff58ba6c62ceaa9b1847ab26c616ea89b1862fbc6c6107eb1b1ace8b46c69fc291b19dbfb86c68d6aa1b1846ab06c63cc681b1852e82873fd63deb157586fac7dd62083eef58c5ffd3d63e0d17758c240c1505aeb18600b3ac615da8eb18bffbdac618beb6b1e358b5ac6627296b19308b9ac616d2a6b19c1e82a638d6317ff4358c283df56356cf5d58f9a04b9fddab18b92a6ac615caeab18bb2b62c3556316e36558dff5d15631e737958c35cd656317736958c78cd256317337158c2acd456316ab6158c2e2d05630aab7e58cc0cd796367376e58c5e9539630d4505097b2c61802acb1864cb32c6b2ae8cb1b5b3827e3e9631e635a58d02b42cc5d4b18bff9fc23296308f57258c2dd549630c5f6258de744107d84b18576be2c61652b8b19ae982a0bb16317254c58c2ce5d163cb5168586a2c62ffe9730e458c23d511630b757858f834418bdb0b18426912b3a1630aed4858c5ffdc1631f595058f6f4581630a0f4058c5c15fe63bb315f98c2eadbe631e6b4f98c5eadde63096b5798c2c1d9e6308074798ee345ee6317ff5b98c2e75ae6309834b98c23d5ce630b755398c317d8e63083f4398c3585f66309bd7de86ecc615dadb318bffa6cc71262eb31862faacc611eacb319969a2cc70a62f3318b0eaccc6162ad33184c1a4cc6160ee3318b83a8cc63e0ec3318bd5a0cc610d6fd318535af4c63e76dd318b5da74c61676ed31e698ab4c63cc2aea0e698c30051a63178d7a98c37556a63d4816a98debd52a630a417298c5d054a630b356298c3654106985318576be4c61306b9318583b64c62f56993186fdba4c61b3aa9318501b24c6c02a5ef6c498c3585e26309bd5898f98c5a263b0d14898c2bb5c26317ff5098c2c1d826317074098c5eadfc63086b5f18c37edbc63179b4f18c3675dc630add5718d37dd9c6316754718c2dd5ec63083f5b18d6745ac636e414b18d27454bc1e6318600a98c63f62c6318676a18c615dafa318bffae8c62c3ada3185cea68c7f7a2ea31841faa8c616eaca318481a28c665a6f231c8e8ac8c61306d2318583a48c62e0ee2318bd5a88c610d6c23186f5a08c63e36fc318f4daf0c614b6dc318bcda70c62d76ec318503ab0c79fa2cc318fd4a30c663c6f4318ff9ad0c61816d4318f19a50c62e66e4318bd9a90c63ee6c4318fe5a10c618e6f8319435ae0c6143ad831efe8a60c63d32e831861caa0c62e22c83185c8a20c61b22f0318628ac0c61012d0318520a40c613d2e0318bf0a80c63e2ac031845aa00c62c5affd18b84aff46151269ccefe8c2bb53fa34e6f77e8c23755fa3164d484073f4618028fd18fd8bdf464292b7d18fecb5f46147297d18404b9f463d32a7d186c8b1f46cf5e87d18b5482903f7a30ced5de8d6745c5a1dbd18fd8a6f462e4aebd18576aaf462ffecbd1d168a2f461742f3d1eb68acf466272d3d1862fa4f462e92e3d18f82a8f4756a2c3d1841fa0f4616eafdd18481af74665a6ddd19b24a77463d06edd18583ab7462e0ecdd18443a37462f56f5d18435ad7462cd6d5d186f5a57463d36e5d186fda97462d76c5d18feda174743a2f9d18b0eae7477622d9d18f4ca674723a2e9d1861caa7463fb2c9d185c8a27461012f1d194f0ac7462e12d1d1854487b9323a3172570e8c7e94ce7da1d18600b07462e4a81d18576bfb461b3abed1856eb7b46ba6e9ed18bb4bbb46b2aeaed1dd88b3b46f66e8ed18520bdb463d32b6d1853292aa3ada30aed4b68c5ffdcda30bab5368c79ad8da331014368c5eadf5a3096b5d68c23d5b5a30b754d68c2c1dd5a308075568c317d95a3083f4568d6745e5a33e335968ee345a5a30ced4968c2e75c5a35d67050e68b462ffec2d1d668a0b461756fcd19880af3462f56dcd1847aa7346160eecd1d8688317b59a30aed6668c5ffd19a3ff517a68e834569a30c5f6a68f634529a3089b7268c2a6d49a317ab6268c29ad09a30dfb7c68c7c1d71a3a86106ce7634615da98d1864cba3462ed2a8d186ceb23461bf688d18bd5bc346160eb0d18bffb4346130690d185bab834756a2083ed068c2bb581a308f54068ccb4ccf99ff518600afd4615dadf518b0ea7d47aea2ef518641abd463e0ecf518535a3d461536f751864cadd4754220a98eba8c5ffd2ea31e0373a8c240d4ea3083f63a8f6d450ea3ab517da8c317d76a308f5283f76d462ffe9b51db08bad4618beab5184b09952396a31fb145a8c5c95e6a30aed59a8c7b8da6a317ff49a8c78e5c6a3093951a8c269586a3) (ReplayFast.packedGroup 6 0x9cf6b24c24bd2c9308c37324dff5d4c931e736324c5dcd0c93f2097d24c78cd74930ab36d24c7d2d34931fcb7524c2aad54930c636524fcec478b98a498fd8bc9262e4ab2498bffb492616ea9249dfc4b8926149aa249c824b09263c728249849cbf126134abc4986d2b71263f1e9c498507bb1261206ac498b42b3126190a8c498b41bd126139eb4498497b5126160e94498b83b91261186a449bfebb11262f5684498435be1262ee6b84986f5b61262f3698498559ba126cf5ea8498555b2126101288498631bc1263d12b0498511b412612465e32c824f2bc5c093173d5024e0125809317495e38601262ffeff89cfc48283b7f13d8b16fc4c5cf527119f898b92bbe2615daaf898bffb3e2753128f89ab67bde262fd2b789b97fb5e263f5297898b34b9e26125ea7898481b1e26144a87898b41bee26160ebb898b83b6e262f569b898435bae261756ab8986f5b2e263d368b89852dbce261bf6b3898bcdb4e279fa20d9cc9c4c5ffdc713174951c4c29358713f20941c4c2ec5fb130db15ec4c2745bb130bd14ec4ddf5ddb13092f56c4ea6259b1317ff46c4f5625eb1309395ac4f8624141dd5898400a562619dae5898bffa9627c312c5898507a1626ad9ef989b97fae6262fd2d9898f34a66261bbae9899e0982c0353131ff364c4c282d13131e3378c4c22cd63131fcb68c4c5aad23130cab67f878627f812a1899440b06273d12818986fdbfa262f56be89844db7a261ad21718cf44c5ffddd1331395744c317d9d13164d4744e5a25ed13b4895b44c58c5ad13f20906d865a261002e6898600a9a262ffec6898b9ea1a267c66fa89e578aea27b162da898fe5a6a262c56ea898f1caaa26f13eca898f19a2a261566f2898fc7aca26108ed2898f39a4a261966e2898bd5a8a261136c289d644a0a261182fc898494af2261482dc8984e7a72263f82ec89cb4082c0359130c016644f8c2519131f197a44c78444885b4898600b5227aa1294898520b92262c82a4898460b12262e8284898660be227c612b889ec58b62265102988986beba2261232a88986fdb222617f688898bfdbc2262f56b0898435b422614d6908985cdb82262eb6a089855db0226190e8089856dbfc26148ebf098b92b7c263dc69f098bffbbc27e412af0985d8b3c2648768f0986d8bdc2613a2b70984e7b5c26efae97098497b9c27a612a7098fc7b1c263c728709d5a8bec26107ebb0985bab6c27e6129b0986bcbac263f4aab098562b2c26b4568b0984d185a4be6131ee35984d14fc1385d3098b92a4c26118a1758f184c5c95461317ff6184c2d950613789f7e84c211d7a130a476e84c5ead3a130a6b7684c2e6d5a1317fb6684ca2051a13caf17a84c78e56a1317590fc775426180295098b92b942615daa5098bffb14263f8285098f90be4261642b9098450b64275c1299098b32ba426f13ea9098423b2426188e89098523bc4262f56b1098435b442614d69109844db84262cb6a1098bfdb042651028109e578bf8263e32be098f1cb78263f1e9e09851cbb82616522972d704c20059c13d8b14704ca205ec130dfb5b04c2fedac131ffb4b04c5eadcc13086b5304c59ad8c130d7b4304c79edf4130a7b5d04c5d35b4131ef54d04fc825d4130bb15504c2f4594130b014504dc3ec1319f2098f39ac8262ee6d2098f19a48261566e2098fe5a88262d56c2098555b3fc304130ad162047f02618d6bc098f35b702614d69c0984b5bb026148eac098403b9023981317eb4604c206de8130a6b5a04c25ada81317fb4a04c791dc81328815204de27db161c4098bffa10277012f809989ca6023701317ff6c04e40253013e009062f7a026108ea8098523b20262f5688098535bc0261136b0098bfdb4026510249a8c804c2bf5fae1e0098b26a80261762c0098f39a00262ee6fff18f19affc61566dff18fe5a7fc62d56eff18555abfc67c66cff19819940ab1fe317257bf8c7b8d6fe317ff6bf8c78e52fe31f8f73f8c5a0d4fe31e0363f8c5a4d0fe31ec57df8ede443dc9bbf185d0b6fc63e0a9bf18400bafc62e4aabf18676b2fc615da8bf18bffbcfc71de2b3f1ed58b4fc795e293f18f1cb8fc61272a3f18fc7b0fc6141e83f1c8f8bf7c67fa6bdf1862fb77c611ea9df1feb8bb7c611caadf18b42b37c613068df184e7bd7c6160eb5f18b83b57c618c295f18bd0b97c6149aa5f18bd5b17c610d685f18580be7c61bf6b9f18503b67c6196699f18559ba7c62c56a9f1bc96b27c63c8689f18fa1bc7c6f05ab1f1850eb47c615ba0d9cc8f8f3bc5c3e3d8b150f8fa94583e3789f40f8c211dfde3d4b15f78c5eadbde3089b4f78c2c1ddde30c995778e12c41531cef184b0af3c31de317ff7b78f48456de317ff6b78c2bf52de30c5f7378e08454de316336378c2ccd0de30cb37d78c78cd75e317336d78c2acd35e3172b7578c26ad55e3162b585872bc7b5628af1d2b8bcbc61742b2f1c478b4bc612c292f18bffb8bc618bea2f1c178b0bc7fae2d210c178c5ffdf9e3d2115e78c2005b9e317254e78c5b8dd9e317ff5678c37a599e316854678c3215e9e309cf5a78c24bda9e30a4d4a78c3185c9e317a15278c2c0589e316334278c2ccdf1e31e335c78c5ccdb1e3172b4c78c26add1e367375478c284d91e30b433c96623c61002f0f18b92ac3c619dad0f18b71a43c617fee0f18bffa83c67fa6c0f1862fa03c76ae2ff718507afdc7fae2df718b42a7dc6190aef7184e7abdc6125ecf718ba4a3dc6149af7718630addc62f42d7718580a5dc62c66e7718499a9dc61666c7718f19a1dc61a66fb718b99aedc61b16db718f15a6dc63d16eb7184d5aadc66066cb71bc96a2dc63e86f37185a1acdc63f46d37185dea4dc61426e37184eea8dc62f8ac371847ca0dc63d7217a4feb8f62c57ae3789f6eb8c211d3ae30a4776b8c5ead5ae30a6b66b8c226d1ae30c6b7ab8c5fed2ae1b5719e59b55c67ba6332acab8c3005cae396b10576695c62e92c5718b92a15c62ffef971d1d8ae5c611cad9718432a65c79162e9718bffaa5c730e2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab6c134c5c95f8d337815e34ca205b8d30bf74e34c2ce558d1ec698f9682a3358d30aed6634c7b8d18d316837a34c5f7568d30d9d6a34c357528d398697234c580d48d316936234c20b508d309357c34c2ed570d3296d6c34dc335d0d19869d5a887fdbd0d308ed5434c24d590d30cfb4434c5eade0d31f3b5834c20d5a0d30cb51720641a615dae0698b1ca81a63c72c06986d2a01a62d4affa9be61afea62e7adfa98b41a7ea75f52efa98bee8d9035f53172567d4c2bb51f531ee37bd4c5a0d6f5317dd6bd4f0ea52f539ba973d4c7f5d4f531e0363d4c5a4d0f53082d7dd4c7b15775308ed6dd4cafed33519ba98b92baea615daaba98f71b2ea651028ba986cebcea619eeb3a984aeb4ea63c0693a98b49b8ea6105aa3a98f62887eb8753172541d4c7b8dfb530d655ed4dc335bb530deb4ed4c7faddb5317ab56d4c59ad9b530b9b46d4c251deb530cbb5ad4e66a5ab5328814ad4cb905cb53090352d4c780d8b531e7542d4c5935f35308355cd4c5a4db353082d7fa4666a61802e9a98576aa6a63d92c9a986e4a26a612b21fd6f8d4c2c1d6353602d1040746a615720df8c8d4c2aedc35316bb50d4c5ead8353086b40d4c37adfd530afb5f54dc3346601dea9de54a7aa61bdeeea9fe54abaa61beecea9849ca3aa6149af6a9f904adaa75312d6a98bf4a5aa71552e6a9cc14a9aa619dac6a986a4a1aa650d6faa9aa92aeaa65a26daa98479a6aa61bbaeaa98b99aaaa69c76caa9846585bd3155316337954c2ccd65530cb36954c78cd255317337154c2acd4553172b6154c26ad0553162b67f87f2a615fa77fade54ea2a5b95309394e54fc2a5d9531ee35654d021d99530bf74654ca205e9530d7d5a54c37eda95317fb4a54c5eadc9530a6b5254c30ed89530abb4254c2c1df15308bb5c54c5a0db15308354c54c780dd1532f615f946a2a7d252c8a98526a22a72152f0a98f269026b615309356854c20b46b5590a98576b82a6810ea0a98beeb02a7e41280a9d4c4bfca62e92df28df94f48a41801df298b92a7ca63dc6ef2985d8abca62fa2cf298467a3ca77652f7299b20adca62ff6d7298535a5ca62fd6e729b866a9ca63c06c7298b49a1ca6105afb298562a2ca376530ced6d94c37a5365317e97594c8ded565398296594c2e75ca518b298fd8bcca62e4ab32985fbb4ca66c82932986beb8ca62d0aa32986fdb0ca62ff683298bd5bf4a614d6bd29860db74a61bb69d29861dbb4a61576ad29867db34a62fd68d29845dbd4a63dcab5298bb6b54a6106a95298b2495e9bca530cb35294cf04d8a530ab34294c3775f253162b050e6e4a6151ad9298f46a64a613421e54f494c29359251a929845682a3392530c014494c2bb5e2531ee35894c5a0da2530b074894c5c1dc25308875094c5ead8253086b4094c59adfc530aeb5f14c37adbc531e9b4f14c296ddc531f3b5714c37ed9c5317474714c28edec5316bb5b14c7bedac5370cd4b14c20d5cc5333015314c79358c5340874314ca205f453f2095d14ea625b4530bf74d14c5fa5d4539c295514c8ded94531fdd4514e88a5e45316935914c20b5a45309354914c5cd5c4531ec1044a688a63f62c2298b92a08a63dc6fc298b09af0a6f566dc299ef49004b38531fb17614c5c9558530aed6614c7b8d18530d5d7a14c24d56853082d6a14c30b528531fad7214c5a4d485308096214c2c9508530ad37c14c7f0d705355256c14cf04d305308017414c2ec550530db16414c2f451053162105807c0a619dab0298bffb40a618fe90298f3fb80a618cea029852bb00a6176e80298637bff26123ebfc9868fb7f26167e9fc9fd08bbf261afeafc9ddf8b3f263e0a8fc98526bdf274d92b7c9e578b5f262e7a97c9cee4b9f26141ea7c9c9e4b1f26ad9e87c9b97fbef27e412bbc9d4c4b6f273f129bc98bf4baf263fd2abc9841fb2f261bba8bc985e4bcf272692b3c9aa92b4f2615a20bb0c9e4c33b5c79317ff51e4c23d587930b7541e4ea2c5fb930c5f5ee4c20fdbb9316ed3152677262ffeedc99440ab72615facdc986fda372617f6f5c98ffdad726100ed5c9862fa57262e92e5c9d5a8a97262f56c5c98435a17262cd6f9c984b5ae72778e2d9c9841fa67261136e9c986bdaa7263cf6c9c9853da27263cd6f1c9c104ac7273d12d1c9f364a47262e32e1c98400a87261802c1c98bffa07263deafec98ba6afb27e412dec985d8a7b261b62eec9921dabb2617a2cec98b18a3b26139ef6c98b94adb261482d6c98fe0a5b2614aaca08f364c28651691a6c98bffb1b263c7286c9849cbeb26134abac986d2b6b263f1e9ac98507bab275692aac9862fb2b279e928ac9ec58bcb279812b2c9fe04b4b27041292c98b9eb8b265102a2c986fdb0b262ff682c98bd5bf32614d6bcc985cdb73261bb69cc9855dbb326160eacc984a3b332611768cc9e264bd32616eab4c9841fb53262ffe94c9c9a4b9327e412a4c98494b0603899317254264c7b8df19317ff5c64e3fc5b19316834c64c3595d1931e035464c240d919316934464c20fde19308355864c79d5a193090d4864ffd25c1930bcd5064e4d25819336654064c24a4139dff49849aafd2610a6df498b0aa7d263c86ef49846aabd2653261e62e7a4c5c951e9317ff7ba4c32156e9316856ba4c24bd2e9309cf73a4dff5d4e931e7363a4c5dcd0e931e337da4c2acd76931fcb6da4c5aad36930aab75a4cf8cde961ab49857eb2d27dc92d8b0c5a4c5ffde6938a4959a4c20fda6930a4d49a4c5c95c69317ff51a4e95258693caf141a4c5cf5fa93f2095ea4c5d25ba93ab514ea4c2ec5da930db156a4c317d9a9309d146a4c2f45ea9317d15aa4c23d5aa9377d74aa4c273dca937f7749c4695262ffec549849ca1526134af94986d2ae526141ed9498bffa6527dc92e949ec58aa527f812c949cf44a25262e7af1499440ac527e412d14986fda45261762e14986d8a85262f56c14984e8a052617a2fe49844daf926efaede498b8ca79261ad2092ef724c5c955c930ced6724c5ffd1c9316857b24c32156c93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb9963ccc2d9d0f331ebf56cc7ee663f62bb99f5ccb6e6619c29b998bf8b2663d7331fb155ccc7b8d9733a39945ccc7b35e73309cd59ccc36dda7330c0f49ccc25b5c7330afd215d68e67b332c3998f63b466307330bff7eccc349d7b331e376eccc5dbd3b331ef776ccc2bf4d80dad998576b366617fe8d99ecccbd6663dfeb5998bb3b56663cee95998bbfb9666121ea599b866b1666be368599bd5dbe6663efab9998b3e83673b333c9994cccf4665d3330bd754ccc2bf46da5c99986b3a266615cef1998be3ac66615fa43ace8ccdc33523330deb70ccc5fad433317ab60ccc29ad03330b077f4cc5fed7d33ae996f4cfda653d330b0f774cc2bf4f575ae998576b3a663dc68e9986fe85a0bed3337813be66da663f62d6998bf5a5a662df6e6998476a9a663edac699861691f130d3316937d4cc37ad753308ad137176a662e4a9a9985ffbaa661866aa998519827fb95330dd5454cddf649275f299863eaca6616fa0d9ce94cc2ced25330ce5166578a6617fea2998fffb0a6615ea82998fba87b7bf933345b5c4c6f2663dc6dc99840da72664f26ec9984b5ab266105acc998f2385a4b1933a38105807d2661096b499a2b38592ba933094d0b87652662f62e4998bffa92663ffec4998506a12663feaf8998b0487f3371330903530c7626612c2464ccc4cc79843fcde8998f308375b51330961059b7226612c20a5ec44cf8265e1330969584cc98cda1331fc5484cc33645285e0998511a82662ef2cc18e04cc5b8d01330c135f8c7fc6665f20aecdf8cc7efdbe33170526ad67c66148eef19adceabc6614d6cf198bfd89c5b1e33eb190f237dc661802b7198f71b5c66170297198670b9c66158ea719da0cb1c6755d22716c38cf3865f633b1195d8cc23ddb6333f894d8cf2c650fd1eb1984b5aac66103670cce58ceb46516331f2d798ceffa56633ed19698cc7a6526332ed1718cc7b8d46330deb618cc211d063316937e8cc5a0d7a3308876e8cc59ad3a331efb18557b4665da21e9ad68cc7ec59a331725468cc7b8dea3316835a8cc2c1daa3308874a8cc5eadca33166b528cc37ad8a330dbb428cc211df2331efb5c8cfc465b233bfe94c8ccf7a5d2331693548cc202592330b25448cda52c7dc5f1198b56be8636233e6190b417446614b691198b2db84662f56a1198435b046619f6811985f5bf866e19a29aadf0cc3385bc330ac74f0cc7b9ddc3317c7570cc33f56831ce198f41a3867e352f61984a6ad8662dced6198f6bad0632c33094d0f6b79866129af1a8d30cc7cb5a831c6198bae8214b0c33174919a97e8663f62ba198b92b686615da9a198b41ba866160eaa198b83b2867e3528a198bd5bc86610d6b2198536b48663f5a921986f5b88661436a2198bcdb0866147682198b5dbf0661012bc19b3d7b706612229c198b62bb06616baac19915c8d953983316e3460cc2e2de83309ab1f496d066e2da606aea0cf8065283317d5720ceffa548332ed1620cc7b8d08330dbb7c0cc211d703317476c0cc5a4d30331725740cc5a0d5033f1a9640ce47a51033bee9780cc2c956033694b0569740661802901985c08ab43c0339fe9500ccb30580332ed106dd600663d8effe986f3b9fa37fd3082d6ff4e47a42d059fe98f71bbfa7afd2afe98b41b3fa6160e8fe9c8f4bdfa62f56b7e984168848bafd31ee34bf4c584d8fd1e7e986f4a9fa707d2ce68e3f4fefa50fd3f1a90b417efa62d06bbe98583b6fa6110e9be98bd5bafa62cd6abe986f5b2fa61b768be98f7dbcfa63f6ab3e9aed3b4fa63e1a3ee2c9f4c7b8dc7d3093551f4c5a0d87d3082d1ce960fa62e4afde98f9caf7a7d9d2dde9865aa77a79bd2ede98557ab7a63c3eab68e6f4c7ec51bd317257af4c7b8d6bd389e96af4c7b352bd309cd72f4c37354bd3086762f4c315d0bd30db77cf4f27a573d31f656cf4d70d533d3176d74f4ca20553d3257b067d727a7f1d24966c4f4f9ba5e3d3aee958f4c78dda3d31f2d7174647a6160ee1e98443a87a62f56c1e98b35a07a61bd6fee98f7dbbba37dd31fb16f74c30b53dd331d104047bba6e19a176cd774c7ec59dd3b6e94774c2bc5edd31f2d4e746dba6cc56d6e99440a5ba642be0dfaf374c30054dd31fb16374c7b8d0dd30b817d74c2fc575d30cf16d74d98ad35d36b9d7574ca20555d30dfb6574c5fed15d317ab7974c29ad65d30abb6974c291d25d32f6172b478ba61802a2e98576b0ba6139282e990a0898a3f9d31fb15e74c36ddb9d316f14e74c240c52f9ece98fd8ab3a63dc6cce9e874a33a756d2f4e98f66ad3a6139ad4e986e6a53a610cee4e9862ba93a61b6ec4e98f0fa13a791d2f8e986beae3a65102d8e986fda63a62f56e8e9861daa3a61576bf28e474c5c9511d376677874c260d61d31f6519f8743a63f6290e98f71b83a6108aa0e98522b03a62c8a80e98693bfda62e2ebf698f1bb7da6155e9f698bd7bbda62e4aaf69b2a4b3da63c728f6984d2bdda62d4ab769a113b5da6191e97698b9eb9da65102a769f904b1da61bf68769921dbeda61762bb698bd5b6da6169e9b698568bada62eb69568d5b4d98ad96d3173d79b462da6198a1ee4f9b4c200566d317b169b4c5d2526d31f0571b4e2aa546d3f20961b4c36c506d30bb17eb4c2f457ad309d16eb4c2c053ad31e2176b4c78c55ad3097166b4c7dcd1ad3544b7ab4c78cd6ad317f56ab4c212c2ea995698b429448bcad30c0152b4c7ec58ad31ee142b4c2f842e69f9698f628214b72d381696cb4c5c9532d31f3974b4ca20552d317fb64b4c29ad12d30a4778b4c7c15bd51b1698b92b45a742d291698f9cb85a63c9a606ad0b4c7fdd82d3fe6940b4c793417edfe6984aaaf9a63ceade69a043a79a62c72ee69a7f0ab9a6b3a270d2e734d7c6d1cd3f1a97b34ee9a56cd308476b34c791d2cd317ab7334c25ad4cd30cfb6334c206d0cd370cd7d34d26d469e5ba698b92b69a723529a69c834ba9a6bc76aa698b92b29a615da8a69c134bc9a6113ab26985ebb49a66c8292698f9cb89a62d06a269bdb9b09a756a2) (ReplayFast.packedGroup 6 0xb00c2dcc35a5f37317195cdcc3265b37309294cdcffc65a351e9b98fd8aa6e63dc6c9b9f3f4a26e707d2f1b98f66ac6e6139ad1b986dba46e7d3d2096cf0dcc2134a055a1b9fb9cb06e6f98681b9af8dbfae64e2e170edf5cc7ec5bd730d874f5cc5e1ddd7317ab575cc29ad9d730deb475cc5beded731f6d5b5cc23b5ad7316ad17b965ae615dae6b98571a9ae65296c6b9af3aa1ae64a56fab9a2628c06b75731e756d5cd3f853573084d755cc235555731f55655cc2a5515731e95795cc2005657317b1695cc7ffd25730915715cc2c0545731633615cc2ccd05731f337e5cc78cd797317336e5cc22cd397309b3765cc21cd597309f3665cc7fcd19730acb7a5cc23cd69730ccb6a5cc7fa52973286b725cc5bd549731e51625ceed0509730a117c5cc78a571731fd16c5cc2425317308c306067a2e71a720a5ed45cc7fcd91730c0b445cc78cde17317333df06c2e6105a3194e85cc59a4143990b98404b82e669e68698d05cc240d0e31c0b986cabb1a301730c8f7f9cc2f2412b1bf398600b7ce615da9f398ff2bbce6102aaf39860ab3ce6114e8f39f19c8207bee7308175b9cc2c3dae730df74b9cc7bddce7317c7539cc203d9cd1c73986c1a1ce615aefb39fe4c878fb767346b5219276ce63e5a9b398fb6bace67a46ab399de1b2ce61946315ac59cc21358131f339865aacce63cead339a7f0a4ce6b3a25cd2f19cc7b8d467329ab619cc33ed06730afb7e9cc5ead7a73086b6e9cc36ed3a730847769cc5aed5a739c39669cd79d453a18d398bc6bd4e6918ab539fe4c830fbaa7317254a9cc2ffdca731fff529cc2e858a73be39429cc27f5f27309675c9cc355db273096f4c9cc32fdd2730b7f549cc7dfd92730adf449cc28cde2730cf5589cc5c95a273c899489cc7985c273160f509cc7ce582730afd409cddf35fc731e4d26c26f8e62e4ade398f30a78e777b2ee39fdecab8e75472ce399acca38e7d472f639a4a4ad8e7b472d639ec4ca58e70c72e6398519a98e79872c639d41cbe8e30c730bff17727e8e62e4aba398f9ca68e3b4731fff196d668e619ea666cf51cc2584194daa398b9eb28e7b1328a3985ffbc8e7a4722ee4d91cc29ac2fb5d2398b92a48e63ffee2398519a88e610fac23986bea08e619fafc39ee1caf0e619ea32daee1cdbfd5d8719c398416824d3d873cc39561cd25251871cc3984b08597b1873b4397a1cc2584154db4398fffb50e665b69439a9e6b90e615daa43986ceb10e66b328439d41cbe0e6be36b8398bc6b60e612c298398653b20e3d073fc9904d36a0e612c21eaee41cc200510730961781cc257d60731f9f681cfaf6416bd90398416b80e77e52a0398b41b00e62eda803985da820d3ffb316e35fecc7b8dbfb31e434fecc350ddfb371cd57ecc20b59fb3bf2947ecc214defb37cc5041a6df663f62d7d98b92a5f663dc6e7d98f56a9f6619a6c7d9c5b4820230fb3fc99069f7ef6612c21e96ddecc2555b7b3e2994decc7935e7b1ebd98630aaf662f42cbd98f82a2f6715520b00f9ecc5c9567b30aed69ecc7b8d27b30bff71ecc7ffd47b3b25961ecfc76507b308e57eecc2b957bb30a336eecc7f4d3bb30bd376ecc7bfd5bb3176766ecc7d5d1bb31e777aecc5dbd6bb30a9f6aecc7afd2bb3177f72ecc7b7d4bb3090f62ecc5a4d0bb308477cecc291d73b317ab6cecc29ad33b3089b74ecc24ed53b30c6b64ecc5fed13b3f99921cc7c76615dab1d985ffb47663ffe91d9c72cb87674db2a1d98f7fb07662ece81d98f3bbfb662edebed9854fb7b663d7e9ed98bbfbbb663dbeaed98487b3b66be368ed99a65bdb6614d6b6d98635b5b66167696d9fcccb9b6795320aecd36cc5c958db31fff436cf3365f5b38ad95d6cc5b7db5b30ddf4d6cc36bdd5b317f7556cc7ce595b30afd1d9d62b662e4af2d9ea6cacb661a4ed2d98f1ba4b66155ee2d986b7a8b6615dec2d98f7ba0b663e72fcd9857eaf36653a6dcd98bd5a73661756ecd986fdab366aad2ae58e66cc5c9519b30c0f7a6cc7ce569b30afd2e1a7536615da94d9d4acb9367b1b2a4d9844fb1366133e84d98f8ebe366cd5ab8d9af8d8d903b1b317254c6cc2bb5d1b3cf59546cfd56591b31e9d446cc360de1b308e7586cc36fda1b30b0f486cc7ce5c1b30afd506cdada581b31725406cc2015feb309855facc5a15beb31dff4facc7f3ddeb308c357acc2934f259cf598b92a3d6615daf7598f71add66153ad7598bfea5d663c3ae7598f07a9d663e72c759857ea1d675d32fb599969aed6653a6db598b83a6d663e0eeb598443aad66980ecb598bd5a2d6610d6f3598535acd662cd6d3598f32a4d662d0ae35985d5a8d661636c3598bcda0d661676fd598f7daf566fad2dd5986eaa756611daed59844cab5662e2acd598f1aa356616b217a8faacc5c956ab30aed6aacec5652ab35f1b72accd32d4ab3176562acc29ad0ab30c6b7cacc2ced72b3ae596cacc7b1d32b3089d74accd904ccd9a9598b92b256619c289598be3bc5663e72c998d8acc3005a2b30aed48acd7c6dc2b334cb50acc29ad82b30c6b40acc2a6dfcb30b3b5f2ceb965bcb31ec94f2cc2275dcb3364116296b96615dace599bc0b2a631cb30c017b2cc7ec56cb317256b2cc2ffd2cb31fff732cc7e054cb30841632cc7d450cb30cd17d2cc27c574b30df16d2cc365d34b30b57752cc7d5d54b316d7652cc205d14b31f39792cc2bf49f59b2598fd8b49662e4a925985ffb89663ffea2598b72b09663eca82598672bf167a8b2bc5984f8b71661be29c598663bb1661b2eac5985abb31663eae8c598b6bbd166102eb459857e999b3a8b30aed4a2cc2ffdc8b31fff522cf7e6588b308df422cc5b7df0b31edf5c2cc377db0b31ea74c2cc22ddd0b30daf542cc5fbd90b317f7442ccc1ede0b32d17582cc5fada0b33e39482cd55a5c0b332d3502cc29ad80b3606d402cc3755ff330a995fccc5fecf10ddf9985ffa7e672f32ef998557abe663c3ecf99844fa3e66153ef79984cfade661beed799857e99ab32f330bff73cce0e654f33))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba854b42fea15cd0b1e4d4a8269a17a5f2c685e05ca1a1614d6097afd42fcda41abdba858b9eb6a17a50a9a8584aabaa163c9aaa85f282b2a1652168a858f27bca163c72b2858ba498deba50b0d5f4942cf8cdc50b1fcb5142c30ad850b162b4142c78cdf90b17335e42c2acdb90b1e734e42c23cdd90b0cb35642ca1add5f1cc858b92a3217820af485fe4cad21668b6d485f842a521692cee485d842a92163c9ac4858b2fa1216137af8859f19ae2163c1ed8858fe5a62162d0ae8858f19aa2161b9ec8858f39a22162e92243af842c5cf5610b1e4d5cfc742162e4a908585ffb82162ffea085853fb02162cfe808584bfbfc1614debf058b9fb7c172e0a9f058b9ebbc179e0aaf058572b1ee39e0b17ff4782f1ee5ee0b17035b82de27dae0b493f583c65c17b562e7058481b3fe34e0b0bff6382c5ffd0e0b0d757d82c2dd42cfdbb05f17cb6c1614d69b058bf5972b3d60b0d695582e16e5960becb14582fb5841571f305fccc82bb3660b08016982c5ec5260b0bff7182c5ffd460b1fff6182ce3ad060b2b6b7e82c5ccd7a0b286b6e82c31cd3a0b174b7682c25d55a0b16516682c79451a0b08117a82c30456a0b0b016a82c7c4412e19505d43cb94163f62a5058583b1416110e8505c482be4162f56b9058b35b64162d5a990586f5ba4163df6a9058404b2416e19a3c72c482c2c1de20b08875882c5eada20b166b4882c37adc20b1efb5082dc3343ed9c1058b92a041617fefe058bffaf817b7f2de058b1ca78163c72ee05849cab816134ace05c302a38162efef605853fad8163c1ed6058519a58163e5ae605ecfca98162e7ac605857eae7e30c0b0c017d02c7ec5740b17256d02c7b8d340b0bff7502c5ffd540bfff96502c59fd140b090f7902c293d640b1f2d6902e6015240b16657102c2d95440b16e56102c2f4d040b1fd37e02ef265780b16936e02c211d380b0c477602c291d580b17ab6602c21ad180b0a6b7a02c2e6d680b0cfb6a02c786d280b0c6b7202c35b5480b0c2d6202c2025080b0b917c02c7925700b0cb16c02cb094148198058576ba01617fea805e97cb2017a2328805af8dbc01614d6b005dbdcb40161b3a9005e002b80162e7aa0058fbea73e3800b0bff477c60017adf2f368fffcc5ffd7ff3e1f96ffcc283d3ff3090377fce5fe55ff3288167fcc2a0d1ff30b077bfcc5ead6ff308476bfcde27de05197f986fdb9fe62ff6a7f98bd5b1fe614d687f98583befe6148ebbf9bc4f85a0bb7f30bff4dfcc5ffdd7f3a3f955fcc7cb597f30a7f45fcc59fde7f3caf159fcc5cf5a7f3b07949fcc5c95c7f3fa791bc068fe62e4ac3f98576a0fe63dc6fdf985ffaf7e62ffeddf9f4fca77e61bfaedf985feab7e62efecdf9853fa37e61466f5f9ecfcad7e62e7ad5f9dcfca57e61b2ae5f98fdaa97e61b76c5f997e2a17e62f56f9f98fa48eaab73f3f3690b2f767e673e699f9a7bdab6e3d3f317ff54fce9de593f30de944fcf07e5e3f3e1f958fcf2bc5a3f3173d48fcc2bf560f1e1f98b92a87e61466ce68e0fcc2ffd03f317ff7f7cc59fd7df3ecf96f7cd7c6d3df31749777ce0be55df3d2f9677cc29ad1df3e2f97b7cc797d6df3dcf96b7ccf8cd2df31fcb737cc30ad4df3162b637cc78cd0df317337d7cc2acd75f31e736d7cc23cd35f30cb3757cc2ec555f30db1657cc200515f317b1797cc274565f30bd12c2374be62fd692f9b866ada63c5f30c6b517cc2ced85f33139736c60be615dafcf98b9eaf3e7f332dcf985ffa73e7e6d21e5ef67cc7ec559f31725667cc7b8d19f30bff7a7cc239569f30ae56a7cc5b9529f30bd3727cc7f4d49f3bc99627cc5a4d09f308477c7cc291d71f317ab6c7cc29ad31f3089b747cc24ed51f30cfb647cc31ad11f30d6d787cc30b561f30809687cc7a2521f3ff79707cc5cf541f3d579607cfcda501f3167d0f2f7fde62f62bf7985ffb7de687329f798f2fbbde62e92af79f9b4b3de67c668f798fe5bdde61856b7798f19b5de62e6697798f39b9de611e64846d3bcc2ffd8ef38e7943bcc243df6f38d795dbcc2555b6f3eb794dbccf2cded51eb798bd8aade617fecb798bffa2de63ffef3798fe5acde61856d3798f19a4de62e66e3798439a8de63ce6c37985a5a0de611e6fd7984baaf5e650d6dd798b28a75e63ca2ed7985d8ab5e61b62cd798504b46031af30bff7abcc797d6af309bd79b4755e63f6295798b92b95e63dc6a57985ffb15e62dca857985e9be5e63fa6b979f9b4b65e7793299798b49ba5e63cbea9798423b25e6188e89798523bc5e61b2ab1798bd5b45e610d691798535b85e619f6a1798f3db05e6130e8179863dbf9e61adabe798616b79e63dea9e798404bb9e78172ae798b46b39e615620ba2c73cc5c95ecf30aed5b3cc5ffdacf3e4794b3cfb1e5ccf3aa79533cc283d8cf356cf433cc3675f4f317fb5d3cc29adb4f30a474d3cde27dd4f30b3978146a9e62e4aca798576a29e61466f279f8d4ac9e6be36d27986cea49e618aae2798601a89e63fbac279fe3ca09e619ca1682fe3ccd32d78f30a6b6e3cc31ed38f3097b13cd7b1e62e4aac798576b31e795e28c798519bd1e7e352b479af8db51e61b3a947986018220bc8f31725523cee1e588f3173d423cf2bc5f0f30a333f1d6e1e62e4ad879e43ca61e61466e879f8d4aa1e74dc21724e43cc5ffd10f3caf1783cc25f560f3f369062f741e617fe90798bffb81e63ffea07985d0b01e77c728079853fbfee62cfebfb984bfb7ee614ce9fb98b2bbbee62f6eafb98537b3ee61a3e8fb98b9fbdee777e20cdedbdcc5da5af730b034bdcc852452f9e7b98f90a9ee62e8208e0e3dcc5c950f730b397ddcfc0a57773215f042376ee615769bb99019a46a3d7730ced55dcc58cd97730b3345dcc32cde7731e3359dcc5ccda7730ab349dcc7fcdc773172b51dcc26ad8773162b41dcc5fa5fb7330335edcc598dbb731e634edcc3775db7362ab050e6b6e6a3920886e6dcc7ffd1b730abf7adcc237d6b730cf56adcfa6e482cd95b986d8b96e61762a5b98b10b16e63c82) (ReplayFast.packedGroup 6 0xd275a52c78dda94b0aaf4a52d435dc94b1f655252c5a15894b0b4f4252c5d25f14b1e4d5c52f0615b14b08ed4c52c2f35d14bf2095452c987c6cc9c8a5d8b49f30b114bf3697852c2a9d614b1eaf6852c5cdd214b0def7052f65a56831a0a5f9b4b02963f6280a58576bfc963dc6bf25c692b7c97664a9f2586febbc962ffaaf258449b3c9619268f2586b3bdc9616aeb7259a2db5c975d3297258583b9c96110ea7258bd5b1c962cd68725d842bec961bd6bb25852db6c963df69b25c482bac96e19aab258476b2c96185a8b258404bcc962c9248b4d992e4c95a64b1749419264c963f62e32584f8a8c961be2c325e9a287a5b064bf5257e92c37dd7a4b17c76e92c2f5d3a4b1ef77692c303d5a4be1f96692ee5a542d18d25d1a282c3bea4b09394cc26d49615dad5258f71a54962e7ae525c312a94962d3ac5258f4ea14961626f9258573ae4962daed925849fa6497e24ae9258587aa4962e92c925849ca2496137a637af892c5c95624b1f396892f3895224b0d5f7092eca15424b1e4d6092c78e5024b09a57f12c793d7c4b290b6f12d301d3c4b1f657712c5a155c4b707b0fe7738967c668e258fe5bd8961856b6258b15b5896b3a296258f19b98962e66a6258559b1896134abaf8c312c5c95f44b0aed5d12c7b8db44badc54d12c37a5d44b1f395512f6095944b0c9d4512c2a75e44b0dfd5912c5ff5a44b0d674912c2d5dc44b0a3f5112ce7cd844b4f7b4112d059df84b0b075e12c5c1db84b08654e12c7995d84b17ab5612c21ad984b0bab4612c296de84b179b5a12fe095a84b165f4a12d9525c84b1e395212c313d884b1fd94212c206412b1f8258f26ae0966272cf58ec12c5c95304be7c57412f3f15504bafc56412c349d104b17177812c78dd604b0aaf6812d435d204b1f657012c5a15404b0c856012c2d3d004b082f7fe2c5d257f8b1e4d6fe2f06153f8b08ed77e2c2f34ad39afc5d8b499ef39f8b1fb147e2c7b8def8b1ecd5be2c2735af8b08674be2c315d91d1e7c58b92a9f17a78ac7c5b035a1f1610cefbc5862baef163c3edbc58fefa6f1610beebc5e6dcaaf167c66cbc5f674a2f163ecaf3c5ace8acf163c72300ae9e2c7ec5278b1ee371e2c2115478b164561e2c349d078b17177ee2c78dd7b8b0aaf6ee2c5ebd3b8b1eaf76e2d089cf3a1adc5c2e2b37164f668dc5d2e2bd7172b8ab5c584deb57163d5e713acae2fdce5cb8b1ef750b4697162cbec5c584de8783b0b8b1fb17ce2c7b8d738bbec56ce2c224d338b0c9374e2c359d538b0b5764e2ce7cd138b4f7b78e2c2c1d638b088768e2c7935238b17ab70e2c59ad438bd9f960e2c37ad038b1efb7f62f1a6411d9bec5cf62b7b171d8a0c0ecf62ebb15dd8b8ec50f7b6bb171d8acec5d0b4bdce31d8be2851e597db161802b6c58fd8b5b162e4a96c585ffb9b162ffea6c58fffb1b16196a86c5da62beb161702bac58bc0b6b1617e29ac58bf8bab163d4eaac58533b2b161ace8ac58bb3bcb1615ceb2c58678b4b174e0a92c58519b8b17b98aa2c58be3b0b16127282c58ba4bf317330abcc584deb6613b98b17254e62c7ce5d98b6b9d5662e3315998b0903680c633163dc6f4c5a7219ee73698b17256a62c2ffd298b17ff7262c7ffd498ba0c56262c237d098b0cdf7c62c5b7d718b1edf6c62c377d318b0d977462c22dd518b0daf6462c5fbd118b17757862c28cd618b30576862c7935218b1fff7062e71142f3da0c58fd8b03162e4a80c585ffbfd162ffebf45d382b7d17868a9f4584f8bbd161be2af458b2bb3d1616ae8f458fabbdd162daeb7458519b5d17b68a97458f4bb9d17e6d2a7458b92b1d162e7a874584debed16c0d6bb458f9c8205bb68b09554da2f4d15d68b173d55a2fcd15968b081745a2c24e5b309f3458b92acd163e72c144e9a2c5c95268ba14571a2c205d468b09397b5470d16180283458b92bf51615dabd4585ffb75162ffe9d45fb22bb5163fcaad45860ab3516155e8d458f0fbd5161a3eb545844fb5516153e954584cfb95161466a545c0a2b151612aa8545f0a2be5161beeb945849cb6517b30a9945f5dcba517660aa9458b47b25162e7289458f26bc517e352b145eddcb45177e729145c78ca4fa3c28b172550a2c7ce5f951c1458f2699ef3028b17257f22c37bd7c8b8e456f22c7ce53c8b83e97722efce55c8b70cd6722cf90463a18e4595d9bcda3ec8b17255b22c2ffdac8b17ff4b22f8915cc8b1e375322c36dd8c8b17b74322c29ddf48b1e775d22c5dddb48b0a334d22f2915d48bd2455522e491417adca4584aaa29163c9af245f0fcac9161272db78e922e00642e6d9245dabc85cdbc48b0bff5122f4215848bf4454122c7bfdf88b176f5e22c7afdb88bec456082671162e928004f622c2ffd588b1e4d6622c797d188b92856e7c7d1163f62b4458b92b51163dc694458519b9117d70aa4458f66b1116139a844586e6be1161526b845855fb61162f7e9845f3c2ba11612aaa845dbc2b21177f0a88458bc7bc117c08ab0458607b41163e729045857e92e1bc08b17255022ecc15808bebb94022c5cf5ff0b0b3925c36fe16e50edf859bc0a7e161bf6ef858bd5abe161576cf85867da3e16126af785856a825b36f0b16396bc2c24e52f0bfce9060779e1610bea785f9b4b1e162e4a87858b9ebee164f66bb858f9cb6e16f2ae9b858fb2970d3d70b1fb155c2c7b8d970b8e8545c2c2115e70b164559c2c35bda70b0aef49c2e7a15c70bd58551c2c7abd870bb57941c2c5c95fb0b1ef75ec2c7ce5bb0bf3694ec2c5cf5db0b3e3356c2d435d9b0b1fcb46c2c5a15eb0b1e335ac2f2214169dd58584aaa5617f30ae5858b1ca96161272c585a113a161615fa1ef6fcc2e2615730bdb797b9c76617d6f23cb2ccc2faee5d30b6b2b54c2ea625930b98290bf4626162e4af1858f9cac61615fad185b303a46163ecae185e0c2a86163e5a1f6ce0c2c33ed030b16fb7f42c5ead7d0b0a6b6f42c37edc5f19e858f26bba163d5eae85c1f4b3a176af21ef6c742c7b8ded0bcc855b42c2c4dad0b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f15c44cbbc5613721e28d78ae385413ddcf158fb6a3c5611daf7158656a50536e2b17256b8ac7ce52e2b288133de79c5612c2a7158f30b1c5613de8715e332827dbf62b08015d8ac5ec5b62b17254d8ac2ffdd62b17ff558ac7ffd962bac15458ac2545e62b0d51598ac2d45a62b0ac7498ac379dc62b0d17518ac225d862b0997418ac7e5dfa2b0a575e8ac255dba2b17574e8ac335dda2b0a33568ac33d59a2bd515468ae6265ea2b09615a8aff0542d2dd515fb0aa54561272e5158b82a9457bc2ac515fc8aa1456a3ae9914fc8ad7c6d722bf1a96c8ae3855322b1697748ac26f5522b09b1648ac33b5122b1e73788ac2dcd622b1773688adf895222b1e33708ac22cd422b0ab3608ac7f2d022b16ab7f0ac282d7c2b0aab49f2778562f1a9e15af8dbb857e352ae15c70ab3856109a1696c70acde0448b5f6158b92ad8563fced6158f9ca58562e92e6158f82a98562d62c6158f39a18562ee6fa158f19ae8561566da158fe5a68562d56ea158555aa8566066ca15e90aa28562f1af2158b26ac8578cca1696e90ac5c95242bbc15710ac5a15442b0a17610aff055042beb490b4b7f0563c9ac664de0afb055b82b16974e0ac2bf4a80dec159f19b86e3582b1f056a0a730563f628c158f71bd0563d9ab41584e6825b3a82b0a4d540a65056105ae4158616a90563f62c415c85c87b8b082b1fb17c0ac2c1d702b08876c0ae2415302b17ab740ac59ad8389a8158400b20562f6288158b92bc05617feb0158bffb40563ffe9015d4f2b805619c2a0158570b00562dc280158663bff963d8ebfe58f13b7f962e4e9fe58b53bbf962f4eafe58633b3f963cce8fe585b3bdf9611ceb7e5ea9cb5f96146697e5867ab9f9747caa7e58653b1f962e9287e5f41cbef963ceabbe58528b6f9610e69be58639baf963c66abe58b99b2f963f968be58b55bcf961156aff0d9f2d7c6da7cb2881365664f966066e3e5eedc85fa347cb1e4d61f2fc6a507cbc6657ef2d7c6d7bcb0bc76ef2cde053bcb093976f2ca42d5bcb1fc766f2e18651bcb0ced7af2c21cd6bcb0c736af2c78cd2bcb173372f2c7f2d4bcb16ab62f2c302d0bcb08ab7cf2cd9ad73cb3cb36cf2cc0cd33cb17e974f2c37742cc5a9e58b92b279617fe89e58bffbc7963ffeb1e5e83cb4797ed8a91e5ec72b879614fea1e58b3fb079612fe81e58533bfb962caebee58bdbb7b9614de9ee5868fbbb962e7eaee5866fb3b96107e8ee5f972bdb9611eab6e5c9fcb5b97b56296e5d2b8b9b97aff2a6e5849cb1b96108e86e58523beb96141ebae58bd5b6b9614d69ae58583bab9618d6aae584c1b2b9662728ae58472bf5c3e5cb0c015972c5ffda5cb0c5f4972f9995c5cb16395172c78e585cb09394172c2695f9cb0da55e72c7e3db9cb0a0f4e72f3d25d9cbfc095672e082599cb9e894672f5fe5e9cb08475a72c291da9cbe8094a72c5eadc9cb0a6b5272c290589cb089b4272c5fedf1cb0d295c72ca2041531d8e58b92a63963dc6e8e585ffaa3963ffec8e5fab2a23962ccaf0e58472ac39615cad0e58519a439617a6e0e58fe9a83963dfec0e58bb3a03963eaeff658f3bafd962ededf65854fa7d963d7eef658bbfabd963dbecf658b1fa3d962d26f7658423add96188ed7658523a5d962c8ee7658bd5a9d9610d6c7658535a1d962cd6fb65844daed962cb6db65856da6d9618d6eb6586adaad962ff6cb6586cda2d97bacaf3658f2facd97e2cad3658f1ca4d961272e36584d2a8d96149ec3658487a0d9796d2fd6585ffaf597d60ac464eeb2f8a653acbec4576b2c2ffd5acbc96566b2fcc15c5f18d65ea4097bebeacb0bff5ab2c7ffdaacbe3a54ab2c7bfdcacb176752b2c7d5d8acb1e7742b2c5dbdf2cb0a9f5cb2c7afdb2cb177f4cb2c7b7dd2cb163f54b2f399592cb090f44b2c24e5a2c9f16585ffac597ccca1e5ee8b2c5d2522cb6b2b70b2c36c542cb0bb160b2e661502cb3cb37f32c30ad7ccb162b6f32c5ccd3ccb0ab37732c23cd5ccb0cb3657c73997d88a8e6585ffbd9978ccab6658f2fb5997ccca96658b1ca9993cccb79d179b4699962e92ba64e332f8a650ccb5f1b7d32fcc157609ba658b92b699617fe9a658f3aba99756a2aa658f1cb2996149e8a65d932bc996190ac464d932c5ec5a4cb0bff4932ec195c4cbcb695132fcda584cb3e334132c7f2df8cb0c2b5e32eee95b8cb1e334e32c5ccdd8cb0d2f5632c79cd98cb08f34632c36c5e8cb0bb15a32fe695a8cb0bcf4a32e5a05c8cb1ed15232e119412e1c465c3d2834bb08cb08017c32c7ffd70cb0a916c32c78c530cb0b017432c58cd50cb1e336432c26cd10cb08737832c284414a1b0658b92b419617fe90658532b8196e19aa06586f5b019617d680658bf5bfe963fd6bfa58bd5b7e9610d69fa58535bbe962cd6afa5844db3e962cb68fa5856dbde9618d6b7a586adb5e962ff697a586cdb9e970f4aa7a58697b1e9796d2eb04c3d2eee95f74b3e3379b46ee963f96dba58615a6e962c56eba58f19aae962e66cba58559a2e963ce6f3a58479ace961966d3a586d8a4e97ab4a0bb0f1d2c7ffd474be1a561d2c237d074b16df7ed2c377d7b4b1ea76ed2c365d3b4b08b776d2c36bd5b4b17ef66d2c5d7d1b4bb1a57ad2c5cf56b4bce2562d275696100295a58bd8b96961262a5a58598a32638b4b1fff42d2d08042f3df9a58b92ae6961252d9a58462a66962e4ae9a586b4aa696144ac9a58f8ca26963dcaf1a5d91c82a6b634b1fff68d2fcda5234b42810bcf786962e4aa1a58576b06963dc681a5867abfa976a4abea5d052b7a961bd29ea58f9cbba97d54aaea5864eb3a96153a8ea58449bda961926b6a586b3b5a9616ae96a5d74cb9a96160ea6a58bd5b1a96175686a586f5bea96e19abaa5dcfcb6a9662729aa5d842b3d63d54b17255552c2bb5954bc2a54552c5a75e54b1e9d5952c2b9da54b16d74952fea15c54b09555152c2bf5c249c2a5fe52a0a97e6d29324fe52fb295794b9ca56e52fcda410bd9ca5857eb3f13d94b17255652e2295994b0afd4652f2295e94b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b358b33bacd612ceab358f2bb2cd61aae8b35863bbccd612deb3358f8fb4cd6197e933585bfb8cd63efea3358f76b0cd618fe8335856fbf4d7aa72bd358519b74d619ea9d358f82bb4d7e46aad358b1cb34d63c728d35849cbd4d6134ab5358427b54d62c1e9535c51ab94d648b6a535bbe6b14d6160e85358b83be4d6110eb935f8d4b64d62f5699358435ba4d62cd6a9358bc6b24d7f932893586f5bc4d63e76b13586fdb44d6108e9135851db84d62d76a1358503b04d6150e813586a3bf8d63df6be35841ab78d63c9a9e358576bb8d63dc6ae35fd1ab38d7ac6a8e358b49bd8d68056b635b6a983673ac6b17254b1ac2bb5cc6b082d531ac7b158c6b9555431af18653871fa358576ae8d63dc6da358f01a68d61406ea358b49aa8d61b3aca35841692f0b146bd1d50f717c8d7d86ab235af8db48d7e3529235922db88d62e7aa2359440b08d66f0282358b07bf0d614bebc359a2db70d65d4e9c35dd5c830fbd86bfc99561ac30fd986b17496c1a630d66f02f435856aad0d61bf6d4358bfda50d62f56e4358535a90d61576c435845da10d6148ef835841aae0d73872af54ec1ae5d05306b1e4d052f7a0d62e4aa8358676b20d62dc6883585ffbc0d62ffeb0358fffb40d723aa9035860eb80d61b06a03585c1b00d62f0680358ff1bff563ecebfd58673b7f5611ae9fd5856bbbf5616eeafd58677b3f563d3e8fd585dfbdf5611feb7d58b7fb5f563cfe97d584efb9f57aa72a7d58519b1f5619ea87d5d4eabef563e0abbd58b92b6f5616729bd5eaeabaf561002abd5af8db2f5681368bd5be61bcf576e2ab3d584afb4f562e7a93d58687b8f562e92a3d58b26b0f5614c683d58b95bf7561956bdd58555b77563c669dd58459bb7561566add58b19b375614168dd58bb9bd75663c6b5d5cadc87fa3abab178d4aeaf1ce5cbabc5d552eafcce4aa59c5d5fceaa17563c9a4086fceac5cf573ab0afd6cead549533ab0a6374eacedfc12bda9d58f71b27562c7289d5849cbc7561a1eb1d5a733b475615fac8d4c8eac5ec5c3ab172550eac5b8d83ab0bff40eac5ffdfdab1fff5f6af2155bdab0b854f6ac5e15ddab1f85576ac589d9dab0927476ac245dedab0b175b6ac58ddadab1f2f4b6ac22bdcdab09af536ac7ebd8dab0c6f436ac79bdf5ab0b6f5d6ac23bdb5ab0de34d6ac28cdd5ab0cf5556afe15595abf2d5456acd16c9ccdf2d58b92acb563dc6d2d58b9ea4b57c8aae2d5e26aa8b562d5ec2d59bc0a0b561bf6fcd58bfdaf356be36dcd58bd5a735614d6ecd5fe4cab35615aaccd5855da3356160ef4d5845dad356148ed4d5841aa53573872e4d58b49a935616722366e26ac5c9509ab1ee37c6ac255571abfc996c6ac2ebd31ab1e75746ae3d5551ab1f39646aca20511ab0d7d786ac37ed61ab17fb686ac5ead21ab0a6b706ac30ed41ab0abb606ac33ed01ab0b077faac5fad7eab08bb6faac291d3eab70cd77aae40e55eab169367aac780d2ff18f558576bdd562deeb755849cb5d562e0a9755977fb9d562e66a7558639b1d561a1687558495bed5668b6bb55f2aab6d56160e9b558b83bad563e0eab558443b2d562f568b558435bcd5614d6b3558b35b4d561bd693558f9db8d561bf6a3558423b0d56147683558b5dbf5561a0ebd558f7db7556106a9d55c4aabb5571aaaad5586aeb3557acaa0b34c6aac2bb5eaab1ee35aaac3675aaab4a2b4aaac20b57e51e555f0aaa95561bf6c5558bfda15562f56f9558535ae5561576d9558483a65561176e9558523aa556106ac9558b41a255615daf1558f71ac5562fbad1558f7ea45561abab0a8f0aac2bb542ab0bff60aac7ffd02ab16837f2ac5f757cab0d9d6f2ac2e753cab0d5d772ac780d5cab1ffd672af29551cab088f7b2af99556cabec556b2ac5f852cab17490f28799562e4aa6558f71b1956157686558f5dbe9562f56ba558b35b6956108e9a5585a3ba9562d26aa558f62ac2e394ab1ee3452ac5e65e4ab0859592ac5f25a4ab17e1492ac353dc4abec55512ac2aed84ab1ebb412ac5eadf8ab166b5e2ac211db8ab0b474e2ade4ec2d25ec558f71ab156116acc55859aa3156105af455841aad1562d26d455865da51562cd61646f22ac5e3548ab5f1b622acde0508ab084d0b577e1561742b855cc2ab6157f472502ccc2ac2585d0ab16af542ac2bf4a059c8558400a21562e4af0558676ac15617fed0558bffa41563ffee055fd8aa815613cac05586f2a015617caff958593afe563e4edf958f8ba7e56192eef95869babe56195ecf9585f7a3e56143ef795848fade562e3ed795864fa5e562d3ee7958f00a9e561202c79584f6a1e562fdafb958519aee5619eadb95cb4aa6e562f1aeb95d9caaae568d4acb958f9ca2e56e2daf395857e9b9b3672b566d69cac5c95272b095571cac5d25472b1f0561caf3655072b606b7ecac58e57b2b1f396ecac5ce53b2b09f776cac2a3d5b2b09bd6d4a736562e7a8d958baabd6561096b5958625b56562c9695958f25b96563c66a5958699b1656116685958559be6562d56b99586f9b665616e699958655ba6562c16a9959819b2656176289958f31bc657432ab19584fbb4656127291958ff4b8657b52aef14d0caca205832b0d7d40cac37edfd2b17fb5f4ac5eadbd2b0a6b4f4ac30eddd2b0abb574ac33ed9d2b0947474ac5faded2b08bb5b4ac291dad2b70cd7fec65a56be36e695f8d4a9a57ce2ac695db8aa1a5613eefa95849caea562e0aec94ed4ac5d55352b084b754ac292d552b1e4b654afd265152b1e33794ac5ccd652b0ab3694ac7dcd252b0bf3714ac2c2d452b16ab614ac31cd052b0b8b7e4ac582d792b286b6e4acc0cd392b889918f17b2562e92ac95d78ab32562c9a8c9584debd2562eaab4958425b5256189694958525b92562c96a4958f25b1257e93284958f19be2561a66b8958b99b6256116698958559ba2563ee6a89585f9b2256161688958b55bc2561be6b0958639b42561716909585b9b82561956a0958b05b02566066809585d8bfc5663c6bf158ff4b7c563cc6) (ReplayFast.packedGroup 6 0xd50d8639a543616e6e50d8580a943618a2c50d85d8a14361b62f90d8f189e143721b27176c86c37ed321b17ab7486c2c1d50f1a90d8b92b2437541a890de7fabc4364e2eb10d86fdb44362ff6910d8bd5b843614d6a10d867db0436160e810d8523bf837bc1abe0d86728ba9bbc1b1ee34f06c23b5dc1b1f6d5706c20b443a1ce0d8b92a3837e352f60daf8dad8364e2ed60db035a583619cae60d8632a98362ecac60d9a65a18365356fa0ddf5cae83614d6da0d867da68362f56ea0d8423a5ae3541b0c016506c5c95141b0aed7906c7b8d641b1fe56906c2055241b0c157106c2a5d441be3396106f6ee5041b0ce57e06dc335781b9c396e06c206d381b31d17606c25ad581b1603664c73037a81a8c0dfffabd0363d3eb40dbff18207ba81b08014a06c5ec5c81b1fff5206c33bd881b17af4206d07d5f01b17495c06c2c15b01b4fe14c06d6745d01b1e755406ca0ed901b64414406dca0de01b0bb15806c2355a01b17334806c2505c01b0bb35006c31cd801b1e514006c28241421fff5dd7aaffd79feadff58b9ea7fd64e2eeff5af8dabfd776720b96e7fafabd42e498ff58fd8bdfd615dab7f58f71b5fd63d9a97f586e6b9fd610cea7f58f0fb1fd63ee287f5e60abefd619f6bbf5857db6fd63df69bf58bd5bafd610d6abf58b35b2fd61bf68bf58675bcfd62d76b3f58443b4fd64e2e93f59485b8fd6592ea3f58fc8b0fd6126a83f58b9abf7d63e2a0d10defafd5d5bbeb178d4efaeb7d5dbeb094d043f6b7d7eaeacdf5cb0ca37d619daf5f58b71ad7d7eaead5f5e4faa57d63fdae5f5840ea97d61026c5f58b33a17d61aaef9f584b7ae7d61bdad9f585f1a67d619fee9f58b07aa7d6169ae8b8e4fafd5d513ebb1f578fac25343dcdb1f5fabab47d7c3ea91f584a682e7bc3ebf57550faf526583ebf57540fad9235fdebf5755f7ae2bd5bdebc2f54f7ae3bd5ddeb1e4d577ac5c959deb1eaf757a63bd62e4af6f584aaadbd72dead6f585c2babd32deb1725737af1bd54deb0caf757a71bd7eaea86f5d57abebd6129af774dd7ac78fdb5eb17494d7ac2c152e81eaf5859c981ab55ebf575657af4bd5f9318af5fababcbd62e7ab2f5c97ab4bd6129a1eeec97afd5d5c5ebfc99517ae0bd585eb094d0b7360bd7b9eafcf58b92af3d61672df74ee7ac200539eb0ced767afd5d559eb0de5667ac2f9519eb1f2f7a7ac780569eb09ed6a7ac367d29eb1fef727ac2d3549eb09ef627ac5d2509eb0b057c7ac5d5571eb084b6c7ac312d31eb0a4b747ac592d51eb1e4b647ac78cd11eb0d33787ac5ccd61eb08b3687ac2acd21eb1f73707ac37cd41eb0c73607ac2dcd01eb160b7fbaca16d7eeb243b1f7f77dd63dc69f75c61abbdd7eaeaaf75dbbab3dd62dde8f7585afbddd7e6720d3edbbac7b8daeeb27174bbac79f5ceeb0dfb53bac5fed8eeb9f1943bac5eadf6eb0a6b5dbac30edb6eb0abb4dbac33edd6eb0b0755bac5fad96eb08bb4faa62dd63ffef375fabaacdd63e9ad3758fd3a4dd610aee37584dba8dd610dec3758b0fa0dd6117efd7586dfaf5d63ebedd758fdfa75d619eaed7584a6ab5d6be36cd75f8d4a35d64e2e245afabac5c956aeb16e36abac2ffd2aeb17ff72bac7ffd4aeb17a362baf49d50aeb1f4d7cbac304d72eb0ba76cbac7e9d32eb179774bac215d52eb16b764bac26dd12eb086f78bac307d62eb161f68bac2cfd22eb1f3f70bac22fd42eb16bf60bac36fd02eb1f5f7f3af54e57ceb0a336f3ac33d53cebf675773ac58e55ceb1f39673ac203d1ceb0a4d604c7d9d7d4eab6758bc6b59d70baa9675e33ab99d61272a675c51a8203b8cebba75433ac2bf5f4ebc09904076e9d63f3eda75c51aa69d71672080ef53ad7c6d54eb409b653aedc5514eb1f9f793ac203d64eb0939459c749d6100292758b92b89d619daa27585ffb09d62ffe82758fffbf1d7ee6abc758680b71d619929c758564bb1d62d92ac758b63b31d6138e8c7584f3bd1d617ceb475861bb51d6146e9475849bb91d63e6ea4758f5bb11d6176e84758fdbbe1d610eeb8758b3bb61d612ee987586bbba1d61466a875867ab21d7176a8875af8dbc1d7e352b075cbdab41d617429075dfdab81d6d95aa0759440b01d66f02807586ebbfed61ac20b36dfdac5c95bf6b0ce54fdac7ce5df6b34cb57dac375d9f6b0a6b47dac3585ef6b0c6b5bdac2cedaf6bae59059b65ed648b6e7b59440a9ed66f02c7b586eba1ed6166efbb5849caeed62e0adbb59a2da6ed6109aebb59753aaed6196ecbb58f3aac2d3176b178d79daff265676b0cb769dae56d5276bb5b571dac7935476b172561dac2cdd076b1e757edaf76d57b6b16395d5a776d63e0a9db5e6dabb6d61272adb5c51a8375b9b6b1ee346daec2d5eb6bc8d506eb6d6d7d132d5b5857eaa2632b6b1e4d72dac2cdd4b6b1e7562dac25850b6b0aed7cdac7b8d736b86b56cdac58e5336b1e3974dac24e5536b09a564dac5a95136b77cd78dac5f5d636b0dd768dac916d236b0b0770dac5c1d436b088760dac5ead036b086b7f5ac59ad7d6b0deb6f5ac7ced3d6b0dfb775ac211d5d6b0a3b675ac5aed1d6b0a077b5ac2a1d6d6b0d476b5ac7bed2d6b0835735af58d54d6b1693635ac780dec6986b58b92bead7556abab58f9cb6ad62e729ab586ebbaad62e0a48a4d55addf35956b1f05455aec2d5e56b0dd7595ac5d25a56b0983495ac5c1dc56b086b515ac5aed856b1725415ac7b8df96b0b075e5ac5c1db96b17ab4e5ac21add96b1f3b565ac211d996b0a3b465ac351de96b08355a5ac2435a96bc8b54a5ac5a4dc96b0c53525ac3495896b1e03425adeb15f16b08ad5c5addf8db16b28094c5ac5a15d16b1e89545ad78cc106dc8b58576a22d6105af0b5a112b18d3616b0be9685ac26f5216b1ff3705ac302d416b0a0b605ac78cd016b17337f9ac22cd7e6b1f736f9ac5aad3e6b0cab779aca1ad5e6b3033679ac798d1e6b0d43157f7dcd62e4ab7358676b5cd62dc6973585ffb9cd62ffea7358fffb1cd7d06a87358ff6becd6103abb3584feb6cd61026)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfe2d8b92af8b619cade2d98e89c3333c5b8e2d7716c597d5c5b08fd6716e105473e58e2d8b92bd8b683eab62d8627b58b62e72962dc20a85a0bcc5b0c015316c5c958c5b1fff4316fd5d5f45be42d5d16c3105b45b1ec74d16c371dd45b0de75516c5f9d945b16374516c78dde45b0d375916c22dda45b0db74916c31ddc45b17775116c23dd845b0bd74116c33d5f85b17495e16c2c15b85b094d4e16d78edd85b08fd5616c5cdd985bf42d4616e5d04156df42d8626ad0b62e4ad42dfabaa50b61672a0b8f216c2bb5485b1ee36216c7ffd085bf5757c16e7735705b0d836c16c210d305b0c437416c5c4d505b1f136416c239d105b0ae77816c335d605b16d76816c23bd205b169f7016c7dfd405b0ddf6016c77fd005b0b0f7fe6c33d57f9b17496fe6c2c153f9b094d77e6c5c955f9bcbcd67e6c23f51f9b0d5f7be6e9f356f9b1f656be6dc3352f9b08e373e6c87cc1bd5a7cd8b92b1f37579a87cddf5cbef3611c6bbcd8f42b6f36150a9bcd8fe7baf37db820b2ed5e6e5d04127dcbcdd942a2f362ec6f3cd86c3acf362f0ed3cd8bd5a4f3614d6e3cd86f5a8f363e0ec3cdb866a0f365216fdcddf5caf7363c9eddcda0fa824fb3b9b1fff76e6e47355b9b08df66e6c2b7d1b9b09df7ae6c5a9d6b9b1ea76ae6c265d2b9b0d9772e6c26bd4b9b0daf62e6c2fbd0b9b17ef7ce6c5fdd739bd1cd6ce6cc15d339b167574e6f8a65539b177564e6c5e7d139b175f78e6d6745639b64413850747362f1a5da4c8e6fd5d5c39b0cf550e6ef7d5839bcecd40e6c2545fd9b0ac75f66c345dbd9b08974f66c7e5ddd9bad750f6b6bb368a761724e766fd5d51d9bc6cd7b66c27956d9b1f276b66c325d2d9b0caf7366c287d4d9bad7506cf71b362e4a86cde966beb362c1ebacd8687b6b36181e9acd840bbab36178eaacd86fbb2b363dee8acd8be3bcb362deeb2cd859ca86e3a59bf5754966f9335c59b16ef5166c21fd859b16e74166c2e7df99b1ee75e66c275db99b1eef4e66d7c6dd99bf1a95666c5d25999b0b054666c916de99b37815a66c2d7da99ba8794a66e5d041a7de4cd8b92a93375d1ac4cdd866a13362e4ef8cd8453ae336152ed8cd8557a63363c3ee8cd8f8faa3361bdec8cd847ea2336ff06f0cde94c9f30b619b80cd6866c3385219b0cc77066c789d419b17a76066ebd34194d80cdc7a6bfd3612cebf4d86abb7d3612de9f4d865fbbd3614beaf4df8d4b3d3611fa245ac7a6c7ec5ee9b0aed5ba6c7b8dae9bf58d4ba6c7fc5ce9b084553a6c31158e9b0a4543a6c5915f69b0d275da6c5c5db69b17714da6c344dd69b1eaf55a6c23f5969bb84d45a6ff535e69b161d59a6c300da69b0b9549a6c5c95c69b0ca351a6f9135869bff8d41a6c5d94df59fd4d8600af5362e4add4dd8a6a7537e49aed4d858aab53750f2cd4d8583a35362e0ef54d8f83ad5362f56d54d8435a553614d6e54d85d5a953614b6c54d8b5da15361676f94d86eaae5362daad94dea40a65361482e94d8ba0aa536166ac94d84daa25361b6af14d859c830e3629b172568a6c5d95229b1f6570a6e6935429b0c0160a6c2c55029b09837f26c2c1d7c9b17076f26c7c1d3c9b08877726c5ead5c9b086b6726c29ad1c9b166b7b26c2ead6c9b0dfb6b26c5aed2c9b0b3b7326c7bed4c9be6d96326f52050c9b7af57d26c7db5749b0a416d26c7ad485ed9a4d8576ba9361b3aaa4d86fdb29362f568a4d867da8613e49b0c015926c2bb5a49b0d9d4926c37edc49b17ab5126c7bad849b0d1b4126c5d6df89b093b5e26c2c1db89b0c874e26c361dd89b290b5626c2b8d989b17c34626fee35e89b17155a26c3755a89b08c14a26c7d0418f1e44d8651a91362f2ac44d8671a1137ff1af84dbffa87e1b709b17256c26c2bb5309be78d7426c5d95509b878d6426c5875109b0ca37826c5e55609bff8d6826c34ed209b173b7026c21ad409b166b6026c2a1d009b1f8735c17fe361802bf8d8b6ab7e3613aa9f8d8b8abbe3683eeaf8d8bd5b3e3617568f8d843dbde362cf6b78d8520b5e363dea978d8b9082633cf1b172553c6ef6358f1b0b3943c6f6e341305fb8d8418aee361b520c78edc6c3005371b0aed75c6c2c1d571b1f0765c6c5ead171b0a6b79c6c2ead671b1f3b69c6c37ed271b0b3b71c6c20d5471b0d9d61c6f9b65071b2ceb7ec6c2c551ac9bd8d8b92b76379b1a9d8d8672bb636e36ead8d948593b5b9b1b172546c6c2ce46ce5f58d8fd8ad63615dad58d8f71a5637431ae58d8f66a96361b9ac58d8433a16363ee2f98de60aae63610bed98d867da663615f6e98d8f7daa63611fac98d8bd5a263610d6f18d8b35ac6361bf6d18d8675a46362d76e18d8443a4fd3431b172560c6ffa35031bee8d0f4b7fa36fc76be8d847eb7a364e2e9e8d855397c6bdd1b08fd2f1d6ba3612aace8dfb46a3a36189aa68cfb46c33856d1b0cc76b46c789d2d1b17277346c5e9d5ae9a68dcd46b1a36170a868d8493bea36162eba8d8457b6a363f5ead74cd46eca35d51b09675546c355d951b096f4546c7c7de51b0cbf56ba6ca361002d28d8600a4a362f62e28d8fd8a8a363ffec28dc7faa0a37611afc8d86c0af2362f02dc8d85f8a723619ceec8d8ba4ab236160acc8df246a32361b4ef48da7f0ad236b3a2d48d8f3aa5236f55ea80cf246c5c95491bcff56246c9c5d091b0dfb7c46c5fed711b17ab6c46c29ad311b0cfb7446c291d511bde0d6446c3395111ba6197846c580dee31b08de606b4237811a908d856bb823619dea08d8f4fb3833811b0c014046c7ec5fe1b17255f86c7b8dbe1ba90d4f86c2115de1b0c455786c59159e1b17174786c2abdee1b17495b86c2c15ae1bb90d4b86c2ce5ce1b09035386c7a0d8e1b0b074386c5c1df61b17ab5d86c21adb61b0bab4d86c296dd61b179b5586c9245961b0c394586c7ea5e61b17115986c3645a61b0a414986c5905c61bfd0d5186d58dd861b0be94186cee6d0171fd0d8400af4362f62dd0d8ff9a74361816ed0d8505ab4363c66cd0d8b99a34361166f50d8b19ad4363ee6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa1d8b19b287612968a1d86a5bc8763f96b21d8b25b48769b5a921d8400b887619daa21d8f3ab0876152a821d86aabf0763eaabc1deba0b7076122a9c1dc1d682873d83b1725560ec7ffd983bf575460eeecb5e83b0de95a0ec7ce5a83bc4ed4a0ef8a65c83b0cf5520ec5dd5883b1f5f420ec237df03b0adf5c0ec5b7db03b0ddf4c0ec5a9dd03b1ea7540ec265d903b0d97440ec22dde03b09af580ec36bda03b0bef480ec5fbdc03b0bdf500ec5e7d803b175f400ec2615ffdb0cfd5ff6c2535bfdbefed4ff6dc6dd50c1efed8b92abfb615dacfed8f71a3fb727daf7ed8583adfb63e0ed7ed8443a5fb62f56e7ed8535a9fb62cd6c7ed86f5a1fb61bf6fbed8423aefb62f0edbed8feda6fb6e19aebed86ceaafb615c6cbed8671a2fb61986f3ed8b49acfb62ea6d3edaffa87b9327dbf1ed71f6e67b547db172561f6c7b8d07db59917ef6e97b57bdb0ae36ef6c361d3bdb178776f6c5ead5bdb0a6b66f6c37ad1bdb08477af6c5f6d6bdb70cd6af6c5a4d2bdb669172f6c7e94de75a5ed8fffb17b62d8685ed8667be7b62e92b9ed8482b67b650766260ccf6c2bb5d3db0d9d54f6c37ed93db17ab44f6c361cbfc1f1ed8576ac7b63ffed1ed8f1ca47b6134ae1ed8552a87b62d4ac1ed84c7a07b7d9dafeed8bd5afbb61136deed85cda7bb61bb6eeed86c3abbb615c6ceed8f21a3bb7c5daf6ed86ceadbb62ff6d6ed8535a5bb62fd6e6ed8523a9bb6e19ac6ed8641a1bb62e4afaed8f71aebb63ffedaed8f01a6bb62d26eaed8f62aabb61586caed8f72a2bb6199ef2edb4c8acbb62fa2d2ed921da4bb617922f28f176c5c9545db0b296176c320d05db1f197e76c2f6579db09d96e76c256539db0d652ffa7b3b615daaced8f71b33b61bf68ced8423bd3b61b3ab4ed8594b53b6190694edc210b93b63c06a4edc56082b8b89db1fb14276c7ffdf1dbf5755c76e4eb5b1dba0ed4c76eddb5d1db0ce15476c2fc591db17f14476c2b1de1db1ea75876c259da1db0d674876c2b9dc1db8fad0f73683b63f62c0ed8fffa03b7eaeaff6d84a8afdb613e2df6d86f8a7db6198eef6d86cbabdb61aaecf6d85aba3db62daef76dc7d68275b6edb1fff6bb6fd5d52edbab6d73b6f0db54edb172763b6c225d0edb0aaf7db6c5fbd76db1e1f6db6c7c7d36db099f75b6e3eb4173dab6d8576b2db63dc68b6d8fffbcdb61bfab36d8449b4db61926936d8b6fb8db75d32a36dff16a105386db1fb141b6c5c95fadb1ee35eb6fd5d5badb87ad4eb6ee1b5dadb0b8556b6c21159adb0c4546b6c2915eadb16455ab6c789daadb0d174ab6c78ddcadb0caf52b6c21bd8adb096f42b6c33bdf2db0aef5cb6c7bbdb2db09854cb6c33f5d2db422754b6db01d92db1eaf44b6c5d25e2dbec6d58b6c99cda2db255348b6ec9b5c2db38ab50b6c300582db0aed40b6c2c1dfcdb17075f36c7c1dbcdb17ab4f36c21addcdb0a6b5736c2ead9cdb0a5b4736c36edecdb0dfb5b36c5aedacdb0a9b4b36c5e1dccdb0d9d5336c2b8d8cdb4b994336c5d75f4db1f195d36c2a65b4db1f214d36c2905d4db17415536c22d594db0bcd4536c31b5e4db0903101e6c9b62f5ed26d8f3aa49b65076e26d84c1a89b63e0ec26d8535a09b62f0efc6d8671af1b62d46dc6d8417a71b6140acb40f636fd1b558db17af6636d355d18db62c906717d1b615dab46d8601b51b63d06946d9b24b91b63e0ea46d8535b11b62f0e846d8671be1b6127a2490dc36c5c95b0db1ee34c36fd5d5d0dbe06d5436c5c4d90db1dff4436c2615e0db0cfd5836cf7cda0db17874836c29ada5f1e06dffd6a81b7bf5ac06d86f3a01b63f2eb3e4ffd6c7b1d7f5b17a759f277eb7eaea9fadfbd6bbeb61b6eafad863bb3eb611ee8fad867e99ef3ef5bf5755bd6e9eb5af5b0cfd4bd6ca205cf5b087f2f8d69eb767cac7ad91f9b30530f5b1fff7dd6c7d7d775b08df6dd6c2b7d375b09df75d6c377d575b16a765d6c265d175b08b779d6c26bd675b0daf69d6c2fbc60ad93ad8fffb8eb7eaeaa3ad8bc6b0eb7bb5a69a4c1d6c5b75fb5b0b015ed6c22442d69ddadfabaa76b7dbeaf5acf6d6c33b55b5b5b2566d6d1ad51b5b16dd79567d6b63f62b5adfabab56b7735a95ad85f8b96b612cea5ad86b3b16b615ce85ad8f73be6b6169abe18dcd6fd5d5b35be9ad4cd6c253415fde9adfabaaa6b7a5eac9adfabaa26b7035af1ad84a8ac6b6198ed1ad86aba46b62daee1ad84eba86b619fac1ad85a69021b035bf5757f56e58657d5bf5756f56e0ab53d5bc2f57756fd5d55d5bc2ad6756c25351d5b0d9f7b56c5bbd6d5b1fbf6b56c77fd2d5b15ff7356e1f654d5b1e4d6356c33b50d5bf5757d56c2d7d755bb6196d56c79d5355b4fe17556d6745555b173d6556d1ad5155b3d13046a7cab61002b2addda0b4ab63cea92ada7b8b8ab6152aa2adf120bec83855bf575306260ab62e4afcad8576af2b7eaeadcad8f1ca72b7a95aecadf856ab2b618eeccad8f8fa32b63efef4ad867fad2b7b15a084eea56c5c95295b0aed7256fd5d5495b1ec76256c5c9d095b08e77c56c5b9d715b1fc76c56ff265315b09857456c33f5515b0b4d6456ca42d115b949159507c2b7eaeab0adf056b42b611ee90ad85a6b3cb3c15bf5755056efcb5815b0b4d4056c2bf5fe5b1dff27336fcb7eaeadf2de796a7cb6173eef2d8effabcb7146ab618e796c5c951e5b0aed7b96c7b8d6e5b09856b96c33f52e5b40877396c210d4e5b0c436396c793d0e5b1f637d96cb46c5215bb2d8fffb6cb7eaea9b2dc5babacb7ea5aab2d8b1cb2cb612728b2d8ff3bccb62c1eb32d8687b4cb63c1e932d8607b8cb6102ea32d8587b0cb62fee832d85ebbf4b6178ebd2d86fbb74b63dee9d2d8be3bb4b613eead2d8b7bb34b619ea8d2dea4ca86e3ea5b0aed5a96c7b8daa5b1fff4a96fd5d5ca5be62d5296c27f58a5b0dfd4296c224df25b0c935c96c799db25b0d674c96c255dd25b0b575496c79bd925b171f4496c23fde25b16df5896c2bfda25b1e0f4896c33d5c25bfe2d5096c2535825b95054096e78b4147d) (ReplayFast.packedGroup 6 0x943d86ceb90f61bf6a43d85fdb10f62ff6843d8ffdbe0f6be36b83d8bd5b60f610d6983d8535ba0f62cd6a83dd382b20f61836883d85cdbc0f61876b03d855db40f63c76903d8f3db80f62fd6a03d845db00f6148e803d853dbff76106abfddb866b7f763dea9fdd8fd8bbf763dc6afdddaeeb3f7610da8fdd8456bdf76195ab7dd8b49b5f76101297dd8bc9b9f76cf5ea7dd8488b1f764572fb10c3eec2bb5f7bb1ee35deec2ffdb7bbd5dd4deec243dd7bb0a7d55eec367597bb0bfb45eec5fede7bb1ffb59eed7c6da7bb086b49eec29adc7bb166b51eee9c1587bb1e3b41eec79edfbbb0a475eeec29edbbbb163f4eeec7bd5dbbbb5dd56eec22b59bbb169346eec2b0debbb53b105e76d77772520c00eaeec2bb52bbb0de972eef3b754bbb0d9d62eec2b750bbb083d7ceee877573bb70cd6ceec2fad33bb17eb74eec21ad53bb0a6b64eec79ed13bb0c7b78eec2ffd63bb1ef568eec313523bb432570eefb1a42c7da1dd85ffb07777cba81dd8b1fbfb774e0abedd9a65b7b7614d69edd863dbbb7612f6aedd8f7abb1a39dbb0ced476ec2bb5edbb1ee35b6ec2ffdadbb0dfb4b6ec2fedcdbb17fb536ec7fed8dbb5f1b436ec5eadf5bb086b5d6ec29adb5bb166b4d6ee9c15d5bb0907556ec79ed95bb0a47456ec29ede5bb163f596ec5bf5a5bb59d1496ef7975c5bb0add516ec20f585bb0a1d416efb375f9bb0bcf5e6ec2b0db9bb1ef54e6eea4a42d25ecdd8f0296c8b59bb0bff666ef037519bbc4dd7a6ee9c1569bb163f6a6ef937529bb093940ae793762e4aa4dd85ffae37389bb1725426ec2ffdf1bbe8dd5c6ec243db1bb09854c6ec34e50cb9e8dd8b92aa37617fec8dd849ca2377dcbaf0dd8402ac3763d0ad0dd8542a4376179ee0dd8697a83762e92edc0e06eedd742e4980dd8b92bfd7617febf5d8f2fb7d77c5329f5de332bbd7784baaf5daf8db3d77b7728f5dedaebdd772ebab75d8fb2b5d7619cae55ccbaecd32dcebb0a6b53aec31ad8ebb1f6b43aec2cedf6bb0c7b5daec25ed36b9db5df94c82bb336bbe6d975aec7bd556bbdc5d65aec300516bb0aed79aec358d66bbcf1569aee9a1526bb0cfb71aec5ead46bb1f3b61aec20d506bbad5d7eaec36757abb17956eaec5b553abb098d76aec3304d6cdad5d8600b357615da8d5d8fc8bd5762ebab55dea40b5576166a955d8ba087d83cabb0bff52aee19758abb090f42aec24e5f2bbe95d5caec797db2bbe2994caec2d3554b9e95d85ffaa576129ac95de8aea257615c6f15de12eac5774e0ac15ce8aec2ffd22bbce5d70aedc33542bbc65d60aec58fd02bb59d17f2ed91057cbb0c4d5d9c779763fe69e5d9e2daa2e3dcbbc25d572ed7c6db8b9ce5d86f5a39762fd6f65d840dad9762f56d65d8535a597612d6e65d86c3a99762ff6fc5ce32ee9c15b671865d85ffbe9761bd2ba5d84a6b69778cca9a5d8f2fba97758baaa5daf8db297784ba8a5d8571bc97619c6b25dce2eb4976e19a925d840db897612d6a25d8f23ad17384bb0d87412ed8ab42f0dfc5d8f23af17768ba0ce2ee2ec338d38bbcf15762ec8ead68b9ac5d85ffb31774e0a8c5d8b1fbd1762e92c45cda2ec2bb5a8bb1ee34a2ec328dc8bb1f23522ee2b041b39c45d8600a117615daf85d8fc8ae177af3ad85db866a61763cdae85d86f5aa1762fd6c85d8ff5a21762f56f05d8535ac1762cd6d05d8bb5a41761136e05d855da81761b0ec05d8bfda01761976ff9d8571afe7619c6df9d841aa7e761946ef9d86ceabe762ebacf9d8faea3e763e32f79d854cade77cf721f34ebcec7ec52f3b172573cec2bb54f3b1ee363cee52750f3b959d7dcec3675773bb59d6dcec2b8d373b0d8775cec2e1d573b178765cec5ead173b086b79cec29ad673b0deb69cec211d273b0d4771cec5bed473b8d9d61cec584d073b17237ecef36757b3b0c2d6ecec21b53b3b080976cec2c955b3b0d031f7173676115a0b6cc6cec7b8deb3b811d0b496d6763c86d59d8626a96732b3b0aed72cec5875f639a59d8676b167615da859d85ffbe6761b3ab99d856eb66770d3a999deb4eba6763d26a99d8561b2676179e899d8482bc6762fa2b19d921db46763ce6919d84b9b86765076a19ddd0eb06763c66819d8699bfa76154abe9d8fa5b7a763f969e9d8545bba762d96ae9d85e5b3a7617728e9d8b7abda76143ab69d8f2ea5263ad3b1ee34b4ec5a4dcd3b0847534ec5ead8d3b0d87346b61a763f62fa9d8b92aea7615dada9d8f71a6a762c26ea9d8b91aaa7619c6ca9d86c3a2a76170ef29d8bc3aca763f0ed29d8bd5a4a7610d6e29d8535a8a762cd6c29d86f5a0a76150efc9d8bedaf2762df6dc9d8b4da72762f86ec9ddbecab27616dacc9d8616a32761012f49d8592ad2763dcad49da92a8fb8b293b0dfb724ec5fed493b17ab624ec29ad093b0b9b7c4ec33ed713b0d876c4ec5fad313b0a47744ec2b8d513b0ce3644ec790d113b1fb1784ec7b8d613b0bff684ec7c8d213b16a3704ec5a4d413b0d2f604ec20b5013b0ac37f8ec28157e3b0b6d6f8ec2f3d3e3b243b778ec32b55e3b17d1678ec25cd1e3b283b7b8ec20256e3b0d336b8ec78e52e3b0aa5738ec2a2d4e3b0a4f638ec2ee50e3b0bc933d77ec7617febb1d85ceb6c779c3a9b1d8626bac77aa3aab1d8f21b2c762d868b1d85e7bcc76120ab31d8be8b4c764876931d8f39b8c7612e6a31d941db0c763c66831d8699bf4763c72bd1d8552b74763e969d1d86f9bb4761516ad1d8b65b347617728d1d8b7abd4762c52b51d848a82833aa3b0c014a8ec7b8dca3b0ae3528ec361d8a3b0b87428ec5e1df23b17ab5c8ec21adb23b0a6b4c8ec37add23b163b548ec21ed923b167b448ec211de23b0d47588ec5beda23b1ef5488ee0475c23b1693508ec7c8d823b08ad5c94604763f62fe1d8b92af876105ade1d85b6a787610a6ee1d8656ab876138a0808e70ec7e351c3b0bff7b0eee8756c3b261f6b0ed62252c3b16a5730ec24154c3b0d2f630efb6b50c3b0bcf7d0efe694149dba1d8f39b687616e69a1d8f19ba8761166))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ffd8fcbbbff63d6eaffd8fd7b3ff6143e8ffd8b9fbdff76afa1ebedbfec2ffdaffb17ff4bfec7ffdcffbf57553fee0ff58ffb0c7f43fec29fdf7fb167f5dfec79fdb7fb097f4dfec319dd7fb0a6755fec295d97fb165745fec2edde7fb17b759fec31bda7fb091f49fec347dc7fb0b3f51fec337d87fbfa1106bf60ff73afafdfdf87eaf7f79bfaddfd8fffa77f63e6eedfdc4beab7f62f1ae5fce6fec2ffd1bfb1fff7afefb0756bfbfe3d6afec7b7d2bfb094d44be797f61002a5fd8b92b17f619da85fd85ffbe7f63ffeb9fdfabab67f6199299fd8564ba7f62d92a9fd8b63b27f6138e89fd84f3bc7f617ceb1fd861bb47f6146e91fd849bb87f63e6ea1fd8b5bb07f63d6e81fd843bbfbf62ceebefd8b00b7bf63eee9efd867abbbf6169aaefdfe4cb3bf6166e8efd865bbdbf62e92b6fd8f3ab5bf779fa96fdfe7eb9bf61baea6fd84c2b1bf619fa86fd8f9cbebf61306bafd8b92b6bf6160e9afd8b83babf62f56aafd8435b2bf63e768afd851dbcbf62d76b2fd86a3b4bf6106a92fde45ab8bf6f59aa2fd8f22b0bf63f4a82fda41a9df8bf9fb0939467e6f3f62e4adcfd8672a73f63e92ecfdbbe6ab3f614daccfd9ad689c5b19fb1fff7a7ec2c1569fb0be96a7ed229529fb080b727ec302d49fb0a0b627ec266509fb0d337c7ec5ccd71fb08b36c7ec36cd31fb0c73747ec2dcd51fb1e51647ec2ec511fb09d105087c3f7eaeab0fd85d0b43f7b2fa90fdd1beb83f7aafaa0fd8bc6b03f75efa80fdefbebfdf63eeebf7d85a6aa263befb0bff4fbef12f5defb0cf55bbe6bdf7eaeacf7d8f6ba3df6169af77d84b085a5b6efbf97d6bbefd5d52efb9b7d73bef54e54efb0b8563bec589d0efb166f7dbec5bbd76fb502d6dbec33f5b0a99b7d8b92badf7eaeaab7d8593b2df6195e8b7d858fbcdf61b3eb37da352b4df6169a937d867eb8df63e72b418d1bec7ffd86fb0adf41bec265dfafb1f375ebec26bdbafb0bef5f1c675f617feed7d866bab5f61aeecd7d8477a35f62d3ef57d8f7fad5f7aa72ec1ceabee25f52afb0ba172bef65f54afbd4bd62bec7e5d0afb1eb77cbec7ebd72fb0a1f6a9c765f613fa997d84abba5f610eea97d8f37b25f62e3ebe38c4bec2ffde2fb917d58bec21dda2fbec1d0bbf645f62e4ae17d85ffa85f7eaeac17dc33ea05f61992fe7d84e3af9f617cede7d851ba79f6126eee7d8f5bab9f62ceece7d8fbba39f77a7af67d867aad9f6be36d67df8d4a59f784bae67d938ba99f615c6c67d8bb28260b0cfb17257d3ec2bb574fb1ee36d3ec2ffd34fbec1d753eff8f554fb16ff653ec2d9d14fb1767793ec5d5d64fb1f57693ec79dd24fb0b6f713ec5dbd44fb0c9f613ec2a7d04fb16bf7e3ec7afd78fb0b7f6e3eef4f538fbedbd763ec59d558fbe299663ee9c1518fb1e5f7a3ec58fd68fba07d6a3ec58e528fb1e39723ec24e548fb0a4f623ec243d08fb09857c3eeb17570fb177d6c3ec29f530fb0d9d743ec37ed50fb17fb643ec5ead10fb0a6b783ec361d60fb0947683ec291d20fb08e3703ef76f5f081a07d8b92b01f619da807d85ffbfef6b3a2bfbdef2eb7ef74f7a9fbd8402bbef6130aafbd8f42b3ef6150a8fbd8487bdef6179eb7bd8697b5ef6c88297bdab1bb9ef7d9bad0b8d3deeeef58f7b0bff43dec5a8df77bc3bd06976eef62e4adbbd8576a6ef617feebbd8471aaef61b0ecbbd8bd5a2ef61bf6f3bdff2eacef6121ed3bdfedea4ef61b3ae3bd853ea8ef61a72ac5ce1dec2815077b17497da07f6f62e4abdbd8bbea6373bb7b17254edec20b5f2d1edbdaf8dab6f784bacdbd8b92a36f617fef5bde0dead6f6100ad5bd8fb2a56f63ccae5bd84c2a96f63d0ac5bd8542a16f6121ef9bd85e7ae6f61a5ed9bd8ba4a66f61272e9bde4deaa6f6105a21fae4dec2ffd137b91bd78dec5d8d637bdb5d68defb7043cbd91bd8f71b86f63e46a1bdb73ab3c53837b172540dec2bb5fd7b1ee35f5ec2ffdbd7b0ae34f5ec238ddd7b173d575ef6d759d7b1fdd475ec797ded7b0d9d5b5ec5df5ad7b090f4b5ec24e5cd7bcabd535ec35958d7b70cd435ec37adf57b081b5d5ec5eadb57b096b4d5ec251dd57b1e47555eec2e5f081cabd8b92a2af617fef2bdd65eacaf6105ad2bd90fda4af6158ae2bd8f62a8af6179ec2bd8527a0af63c0afcbd8be4af2f63fd2dcbd8505a72f61166ecbd85b9a2213597b1ee3665efd2f5197b392314d57d2f617feb4bddf2e858fba97b0bff4a5efe2f5c97b1757525ec59dd897b0b6f425ec327daa71f8bd867aae2f7167ad8bdeb9ea62f71e7ae8bdc05eaa2f7a17ac8bdd05ea22f6170af0bd868bac2f6195ed538e85ec2545217b0b17705ec325daa71a0bdaf8db02f7e352df3cc05ec2795fe7b08975f9ec22bdaa71df3dfabaa7cf7ce2aef3dd39eabcf63daecf3d8b77b54e31e7b0ac77b9ec249d6e7b1f276a9c75cf61bce973d8b1bb9cf61a6ed538d39ec5c958e7b2717439eebb35f67b34cb5d9ec29adb67b0c6b4d9ec2cedd67bae59559ec260d967b1f396c4c62cf7eaeaf33d8664accf6138ed33d85f3a4cf6146ee33d849ba8cf63eeec33daf8da0cf64e2efd3ddfda9b2b37a7b0bff6e9ec5ffd3a7bf575769ef14f55a7b0cc9669ec271d1a7b0be77a9ec28dd6a7b09376a9ec2edd2a7b1677729ec7ddd4a7b0cf556ba714f62ffe853dff1ebe4f7c27ab93df60eb64f618fe993d8f3fba4f618cea93d8533b24f614ae893d8b2bbc4f62f6eb13d8637b44f614de913d848fbe8f3c27b0bff509ec5bfd827b0c9f409ec2dfd5c79fe3d85ffaf8f62ffede3dfabaa78f613feee3df60e835fb5c7b0bff671ec5ffd1c7bda3d7b1ec59fd6c7b0c676b1ec299d2c7b0a57731ec595d4c7b17b7631ec31bd0c7b0a6f7d1ec347d747b0b3f7d08768f615da9a3d85ffba8f7d83aaa3d85b3b28f62ece8a3d8babbc8f63eaeb23d8f3bb48f616de923d8bb7b88f6153ea23d8b5fb08f701ba823d84aabf0f759babc3d8b9eb70f612c69c3d84aebb0f70fbaac3d8b1cb30f63c728c3d849cbd0f6149eb43d8487b50f614fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xec03c401ab00fb532cc03863fa300e14fef4038b3fad00e3cfed40384bfa500e18cee4038533a900e14aec4038b2ba100e176ef8038bdbae00e18ded8038537a600e123ee803868faa00e167ec8038b9fa8ff310070bff7801c5ffd6007bffd6801edff520070b857001c345d40070a376001c32bd00070a6f7ffeed5f42eddbffd85ffb7ff62ffe) (ReplayFast.packedGroup 0 0xfc0385ffaf00e2ffedc038fffa700feaea)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 85, 152, 175, 212, 215, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h85, h152, h175, h212, h215, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b106 b107 b118
