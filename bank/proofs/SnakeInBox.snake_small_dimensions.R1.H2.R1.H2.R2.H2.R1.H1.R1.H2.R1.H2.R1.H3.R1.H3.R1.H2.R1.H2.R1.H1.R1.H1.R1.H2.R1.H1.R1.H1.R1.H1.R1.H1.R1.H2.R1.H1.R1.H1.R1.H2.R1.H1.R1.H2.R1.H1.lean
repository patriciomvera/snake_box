import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 3959660571) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765)))) (.fork (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307581975)) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 128107132035209)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710733) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130305886822541) (.fork (leaf 139035177109789777520525452) (leaf 61028331806791)))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65427317923927)) (.fork (leaf 65426915254343) (.fork (leaf 65427317907539) (leaf 65426781003847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 1941613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 149311710749391465442230478) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186217) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (leaf 4473225))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506065) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4522451))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 117657945423896) (leaf 10201423896)) (.fork (leaf 10201489432) (.fork (leaf 136349643374616) (leaf 11543085091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 15033172003)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 1794115) (leaf 15033172035))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b3072283514127123c98400820243d020c51052887c24109e164f1c0448726149608ab11984bb266a6228b11364c8cc413e13ac98400835041c8209f11f8887e4259930d7d0f3e89326166638c992488238a51930d330b8185eec14961f3a97a4c2bec2df61e8693a4c5cac3e96166b05cc4cd261496086a91a4c2ccc7a930b7d0bcc4b5261496092a9aa4c5b4415a20c929ca4c21ac2f3129498610824e262930b2506d18358c117616bb052587d2c11560a9b11988799278930b330fcc85eec48930a4b04b54e1262d120de516708311a409316b30fd5879ec3ce60ac5046282ba2571316b3045587aac14960ccb045d85eec16f60d630599886261b4608f30f394ba263e620c889b44c5a243f020e4704fd87bea65130c3905cc48a2612960d9a9e44c7e2c1bc92c898fcd8332c3cd617989c44c96c42dd52889840483494134a0c8905c485bca6e131ea31e8485eec149616eb060c834e27a1316b3069982ccc1a061653069c85bac3dd60a4b04a58c7c43cf632309d04c5acc18960d4b052582d2c2f7631f104bd898c2701324b10b784a02667e20a03069985eec14f60a4b0665822ac3e563df099f8cd4c451623df1919887bc25be31e730b2987c2a4be30ac90f324e7c61702173106444c7c6117617bb06b18280c1a6536f18b59893c41ac60a030551834cc79e31e730bdd8d3c61496167a9278c5acc11760abb052582d2c2cf6087b0f398594c1a653b71866482ce256e316b306258352c14960b4b045d85eec12f60d6318b8c34cc42e30a0b0f394f9c63ce60ccb05bd4d9c6164a0da319384e9c614260e1306e84c9c6167216eb0f758292c129608bb0bdd828ec1ac6207185998fec62cfa0cbc97d8c5acc2cfa1fe30f3982c941b460d63059c8b6c6117635b1852585baa4b630a4b045d82e8c161a1f6290d8c5acc11560aab0f558292c16960ccb045d85eec1c760b7b16e84d2c612b21f989258c88c43d4628b18b59824ac16561f2b052582d2c1996167b055d829ec6c612331840485ca41a520c889a98c5acc11561eab05258332c117617bb05bd8d8c61ac62631869982ccc2ca632318bb9879ca4463092b1e4887cac43a20ccb0b3e829ec166530318b598312c1a9608cb052582d2c199608bb0bdd825ec12762dd18599832f42cfa1fe314e8c358c63a30da30f39487462d66092b059587cac14960b4b0665830ec2cf60abb053d832f41ac60b3306d18c3463fc61e729068c2024125617bb0f7882ccc2e520a130644832f415562d5185a5838ea6aa309dd04fe8de4272a3174305a187efa62a30cbf04fb82ffc2cde0ddf06ff8353c3f7e35910b8f4894651220aba9e28c35b4166a099b0bcd8292c3e960c3b063d8fe46197a0a1305994de4617fa080a93c8c292c18960b8095c8c332c3f95339184008352c14d62d919d1082e026b230c8d18c84964618760cbc9cc8c5d0c6321299185c682332632322c11ae08df045d2309cb0fe58292c19960c3b0b3d87aec4d413c91865e8b24614960c3a9a48c358c492337e1043d4e24610260b329448c2d2c165530918454832342f213f1185958bc4616960bca9b88c2d344e2323110fdd4ec46149617ba9588c5eec66230a4b070d48c4612961f5a9e88c7bcc3d652d118f918202a6a230b4b1288c29ac17313911872385a22522309fb0bc34c44661021ff10f3c837e41a6136118623833ec3d2e0d9d0f6e4c8463ec62211869a8f04615760b4b05cd4d04614960b4b061d82aec60233781065e480462f323fe184718bf8614d637e185a582aea4fc32e810b444ef8618121eb307238219c1b2e24e10b4485b7414521ff306f24c7861a6a0b991f70c7e6c19961e6a9b70c292c12d616eb1570c7e64167132e19470827ec49c13ce18b458379259c30cfb0bd34d38613f60d969270c365c3f161edc9470c277418ae0837043e8bd8611660883055949d862d1a1edc9db0c200410120b81064482884165217909ab0c2c5416e9256184008202412c20d6106c848586101216b30f3982dec19961eab0f708322264c3094b0f75824e278c30e3b05a5825ea68c30cfb0f4b491861726090e9c30c5acc189637a11ae0481862d6608ab11608de8614961ec304e18cc02574309dd047e87bf415653da18592824e25b433f810fb189084174a1e7b06bd8252c3e961eeb0bb58fa024d433f8119104ea8610e216a507144ca861002380104044f2862d6609cb0fe58292c1996096b0b75830ec2cf61ebb1fc08b8847c4208bd06398d484174a3a409690c22741a99352190908348c3f321f1105d182ce242430ba305b14f886174624209710c200415020af719104e88610320b989510c5bec194d32218b598908413863fc11820879ca484316b305b187d8c3d86202186c5879ca7f8316b304e18cd026f83080104048eb04170209110bc88f9043e520c889ae0c5acc18960d4b04658292c16960ccb045d825ec12762f409d60c20246c823e41064448b062d6608ab055587aac14960b4b0665822ec1c760b7b17a0cfe043ce60d8b182087d8c66831ea3065e48d0610121fff0baf832226a831f110bc84950618120ca9055485a22628308091a2085aca7c830b29058885e426c831f29047087e4274830ba30fb14a9062f0e09fb06cb8f1063f1616dc9620c264c10f93441853983222488308090b5987c243ce5304186c58208c11c53f8184c58368c3ec5378186118238a4f0317f10ff8829c467030c310fc048e0617461f1105b1828344b0308bb05258596a53030c95059a4c60614960cda90c0c252c19753e818fcc824e25d030cfb06234da06197a268185c0824ec199608ca9940c39243db92281861182d8a79030cfb04fd823ec2f0e38818fc0829c42fe13081860087bec2f0e1f81063885fc24e03165b05258216a56030cfb047d4cc0611760b629180c2d0c2f313d018462879925a030c010f7d85e1c2fe21ff106388840610621f809f00c2c941b4617389b00c30043df61727055387e043cf2083104fc4b00610020809044f8e00617020c8906a582d2c1555) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a6941ac300415f60ca70fc087b042d8209f893eac7ec42d113bd5865d8238a57ab382904714cf563efa0d3b059d8292c1296167b065d8a74253ab16d905a5833aa43ab17d11c884fb5610121f290594832224dab0d87067d85a9a55ab2a410bf84cb56100216b30b75830ec197a3fc105e18a524167130d58b5987b0c13860d6297aac284c129937558fb485e624eab0abb144885bc256ab0c5b0bed82a743ee93d5584ce85a225aab0e1304748c2a24aab221104714e556630217ba94aac9d242de1315585258855610d60b989f2ac2004101216b3148a836943f4a3315114a85a0412c20d6105b087ddc1c022d9513ca837742cfa08231dd449e562d662c29052585eec1666177313144b656652a2c29052585eac10d61f6b045d85eec15b20d6305998a8a418262358994ac3774425122959198822ac3d560a4b0665822ec2f760b7b059985acc4f521ec30bb9879cc1a1a3f80998ac20041b520ba9065b88cc41746326106554a45610022615068087c04107a093d1f42498562d6638e517728cf946eca09c305e182f74187a0d631e62822ec15760a4b05a582cac3de209f10fa88b91267cb080104048358416c21f77070085c0451d23e850f518d2447a112ee58400820242d661ec31bb28358416c20e010b808a3a46e123e849c72c20042fca0b01044087f741c7a2fd89bb2c200449621ef104f889e943ea228e91e6287a8c74120b81071082484104228c90b298fe9444ca0a4b0b75891941a7122658b5985eec16661773100c491962d66096b0b3d87e6412461e729fd2c358c15760b4b19c849e96100216b31a128b294794a2a3918a4879cc788a1fe31c1c831041282394504b5830ec3f323fc11552c5b641ac622a590c0823aa794b3b4504044b2962d662b291592833cc12b234b104b58292c163617bb0f6287de416652b25840485acc54722fc50525822ac12d616eb061d87dec19121f99065e8ff041a4a0cc90b648248c2e721e73068187c2a684b374511e28a8e45f8a0a4b17228208c59892fc58b5987c6c2f761e65059982c94646123c5840085acc19e62cc50525826ec2f760b330fbc859f419262a290b688f31474123d091162c208417013cc593c28d362598b08090b59822ac2cf62e450644879cc1bba0cc91b384dd1610122b451da2cae245d112b458b598a8e462921e731e2287f8c5c8a3945852587c6c63e21e65069288ca25c8b0809045585bac18760c891fe08349476e13c45859985eec3f76087b05258252c169608ab0bbd8326c51121e6493c2c20042d661f0104408c6143d8609c306b182aec16960b2b10c24c61649622185865887bc27d0b080115fc85f94690a34d906d482ea4175e367912bc8f812690b0801040485acc15020d6105b087ddc1c120cbd12588d9c418760e3b04f88292c1696082b0bdd825ec16661e7304268f3627c0b08010b598d36413520da905d482ebc6cf223790592883e47ff20b330bb9879cc69e220189ffcc5acc2f7637f98525859ec77f30e230f394afe610022fd904d4836a417520cb705d78d9e44af2237905928dbe4149639489b7cc20242d66167b0f398a3e416661fbb14148252c1712177b172c4a3e62d661773107cc8ea44f513f7984538329c19f616fb062387e9c4a823c8891bcc79943e360a4b0b758c4a24af308090b59826941b1216c504f88cae41255367984048fee4166617bb053d8292c199608ab0b7587cac19121ef10692833241c713fb9840485acc7d7209f1049582cac14960b4b045585bac2cf60c9b064483494127221890f324fae62d663839149c826943ef234b9195cc292c2dd6167b18e8824e2697308090b59824ac163608bb0f7887b144a721e730f3d82dec12960ccb0f7587aac1c720cc90644494e61b46393986918358a527316b3151c879cc164a0da30f32824e46b621f1a951cc20242cf60b7b05258332c3e361eab10ac4e0e62d66081304798304c7ab20dd097ecc2004101216b3166c85a041ac20b610fbb83824197a24b11b38830ec1c7609f1052582d2c105617bb04bd82ccc3ce608131e6cc304c1ba12cd993ac8d366100216b305c08312c60620a4b0f618270c11760d6293acc2004102a093f06868d96246b30ae90bcc4f5661012082b06158292c129608ab044d8856619120d250f324b9661c4616f29b2cc5acc57320b330bdd821ec18f60a4b05a587d2c2cf60c9b055d859ac11c61f631fc0879cc19e632890f324ae66101216b31df4884644d320a4b0495822ec3de23f810f3982dec19961eab174449a66101216b3045585bac2cf60c890f39834941b463f81065d82aec2d76094b05a587d2c2e360b2b053582a6c3de209f10f32833243ef20b390bcc879643d892119840485acc40320a4b0b3d879cc164a3f81055d85aec16961f4b059582a6c13e20d890f3248066125609bb04f88334411a20c929df4c5acc3ee617730471832ec12960c5b04ba497a610120abb0f5d82d2c19960b2b0fe5827c413121f909d74c200470c20b809974c20043fca081505d187c443ec6258106064a3a61bba0bdd0bee87f74107a23c911188c0c43de209f106588200410120b8106b082d841c12367119348384c14262fb106e8859ec1496082a9934c5acc166617bb043d8292c1696167b055d879cc104627a89fd4c23ec19f61e971e2049ea617460d629dd4c2ccc6ce23cf099d4cd3c43ce523a9855d8f6a616962da9853585e626b53094b05dd496a62e561f4b0b3585e6263531f9110d4c316c12960dca9754c311c1c8e0cfb04fd8245c142e29909154c311c1c8e0cfb04fd8245c142e0b8d06664c2a616661f7d0fdd8bca612960b3a9b94c332c3d75272995c887aea765317490b444aca62cfa0a231e2448ca6101221b106444b4a63e1a0c231294c2cd472533c1104714a4a612960c5a9894c2e8c1271212985d18c9c27c53082b0bdd8e9c41665262995148f42464e12a298b598368c7f823c610f394b0a62dd60c3b1fe082ce270530a4b045d4a0a62f760a7b05258332c11561f2b136449f261012) (ReplayFast.packedGroup 6 0xc4b06a58232c14960b4b0665821ac1176097b049d85e6440ea3783865e825f411c53b838400830ec12760a4b06658272c119631dd0fc84e60e100224830fc882b8417022e8386258352c11960a4b05a58332c1176097b049d881d46021248384e58c97414960c2312c84820e100216b3059e87b0c13860b63045d82aec3d760a4b05a58332c18960a6b0fe58c40e17021799052087e425c0709c305b14d80e12d20ce1197685e6254070b9917f082d8a440709dd0bfd89bf43ff608c30fa18595c10f9300386b482362400716a3065e4fff614160b0497fec348c6ffb0d0d047149ff669fa2bfc9dfec22ac19112bfd8b5985b8c13c60d049efec2474181208fb0f7d833ec13f60d870723893843fe236fd872485a224dfb08fb0f7d833ec13f617d71d1a8938259fb17430b474d3f662aa0e1a927ec5d0c1b7d38fd870d8246c1496094b0435828ec667a0b9893bec312c1a960a4b05a5824ac15563df096bec2fac1c360a7904824e5f62f3a168894bec7dc41609317d9d5e8200242fb35b104354f9f613f628e0973ec2e0414320b98933ec302449c21edd04fd87a5c132e1727067d85bec3cf20c4705a38a0d42d120e310ba44def6149616e11ca64eef65e220a6a95dec3484170133bd84f88d6d42cd53dbd8400826a41752355d0fe74e6f613ba0a1d0f6e8e8d47d7b1f430461821f26d7b091d041887fc2757b0c4b196a82e02657b08ab05558292c1696086b06a58e2f617320801060c8e8847e7b0cbd1baa82e026e7b09d3043e49cf63de209f10458896d2667b0c431bfa48cf61996093b065e4b4f612d20b809a9ec5acc3d8609c30bb14a4f61156172b1eda87bc27c7b0801040485f943fca0c15063b8223c2f3e0acf0bef830fc11520a3504cd82e6c14960b4b04558336c17960c890bc8822c41392082c9eeec24ac5922235c9aeec7e44612239dd86888c77253bb167d04714c77615c20b8090eec2004166a0d3513ae8225411aa2680956ec2e6c3d7622dd859a834d43ec61e7d0701832f271bb174310308e18416c627291be04bd766322349d11ae49d76166a0d350f8a87d541979235d87218210c19792d5d919685baa6abb0d2304f087e4419b220ad06e5485761c220c889f2ec278411521f909b2ec263c12ee3191040f4a97617460dee992ec272c3f960a4b0665859ec3d7625f49c2ec36d42de9285d9fc6824342f720c0104ee8b1b417ca0a15070a87ef414ee0c8f0b9787e7c167e08bf0b5e826f46eda16cf138e8acb42edd269d868a8ded4166a329d903a8d3c413353c9d8525822aa593b17110bc84d27618760e3b049d8292c16960ccb04e582aac119637c0938ec5964503a16d306e98f8741bca17a70633833ec3ff60c970bcb884762f3a3e2c9f0ec21e42fde381d0bce8e6443fbe16b50bb387d9c19f609fb064b884b2703b17831e764a076639a17d70feb820dc19f616fb04fd8271c2d4e0ca7049b8219c1bca08790bf78326411520b85059887c4442da17910ba882f2c512208f09976c29ac5e221f909e76c202410f217ef10308322419220d251f2082e8c6dc209ca9bb6c5f443fe20b870bc385bec13f60b47065387d5c126e086706f2899b442db1e930bce8202c3db217f89336c7e8c3d26179d040585d2419ea08a29636cb8b42f3a0c0104ee89ab43d5208690634829a4156e1ff7069787cbc3f5e0a6f06de8d3d42ee22e4d04fd8349c10ce0de510e687e8c649a0c789356c3004615a17d70feb833ec2df608fb05a38329c3f020e311ea64c2b63d262d2c9056c252c11d53f2d85cc8bcb63ce6372d9a78821aa4e5b0df705078acb611523a0c9996ce0a41155232d85258272a7a5b09fb062b4b4b651c208b304fd85b4c1ba616971096c365c7c5b175d056e4b8b613ba1ebd06c98c8b42f3a202c9916c30042fae1fd7067d85bec11f60ca70fc0838c477e9202d86008277415662ba10b7e897343f020e310bfc82a9c13f60d3704054973611f60cfb071b8202a639b1e93045948736180209dd0fd4821a414d22e4d04fd8219c1bca087906178fd342fae0cfb0b538cdd41ba609849fa6ccd341ba633750f49833ec114e0df899a6c32cc2f0631909ea6c5d243d821e930bfc495361496394d84e587e42529b0d8d0f564c5363f4617490ff085a325c9b098704d387a14130a0dd306b84c9363d661fa30f838249c1b2e0ad70b4882b7413720a8b0bd14fe3618020c0904ee8d63410d20a6918ba8d3d4139a177117ba4d636180209dd1cfa82f94142a0e15053b8323c2e5e1f9f059f822fc2d7a09bd0fdc89fd42d9e08a9044688234741a176e9046c9434106e0c3704fd82fec10ce08e706f282ad410f21fdf1cc885fba4a1b1fa30f4985e74156624e104fd87d9c16ae0ab506614e8361a4609e10fc88272c3f960a4b0665830ec2cf61ebb103a85d8c11c608031bfac250c197927f5959a886d277eb09e90bfc4afd61ade08a91efa48fd62e220c889efac348c13c235f598d487dd24beb207504714e7d62f3a24e10f6e88bd413f6099706c9820dc2df62ba1049b8202a45eb24e11e7ac27ec3d2628e09a7ac5d3c2fa21ff116ba8c3d654420b86907ac2474143a1ece97baccdd419f608a70f4b8ca045ae933758b4385a9c1ae21e8496bac300413ba1fa90534827e252eb0afd0be04c5d618020c0904ee87ea410d20a690f578374c130a16a704d3833ec13f608a712708392413f130758b8a82e0240eb16b304c5880825f6b0a4b0fbd4ded63e1a0d23068a894a2576b173105c04ced611660a8505fc4f6d611620c8896dac334413e135b58fa585caa4b6b0ab10b688ca82536b175505c04c6d61516175c90dac3024123a28b5189a87e8c2f0e1f870423827ec17f61ffb127085d5c146e3b34945ac7e8c188e0cfb0f4b8355c2fae1edd1d9ac330c74692b35860483874156a17670473833ec17f60c470fc38c4d63fe217f10be889f525c6b0d2304714d8d61a460abb04714e8d63d6609f305594c8d616962235843d834ca786b167b0b6c8d0d614961f6a921ac23ec19f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b11b5c292c16960c3b055d895ae11c61f6306118800a62d7083f0ff685f7a7cd73a6b0f5f4b9ae14861f83065e499ae52960df69d35cf42c3fda087e9935c216415b1226b84008a0a43de22a7305688aed270d716fb049b4a1ae3d2e1edc9835ccc441609206b84128802a7f570a4b0b3d8deae13461e7293d5c5acc53561e730b3d825ec14960b4b0bdd838ec78a60d3294d5c5acc15460a0b065e8bcac1a6536ab8bb485e624d570b6905c04eaae3e3a16f29555c5acc1876167b15454f2ae1002080906288594415f138ab8599880cc15f130ab99ea85aca41571f97067d8355a5e573b11061d4dcae101208c912f84ecae3e5628b106658280c14f60d329695c31d410ea0a4c9295c5acc12560b2b0f958292c16960ccb061d82aec14f62f0b06994c8ae2d662e8b1ea5831dc111e093f1ee583194466208ab0f558292c199617bb05bd834cc12a63a4a91e5ccef42f313dcb8bdc8972c60960b3292e5c20242d66234b19a58c12c1a660a0507028832c3ce6167b0525824ac16361f1b045d82bc43cca0d8917fe87b12419716b30bb9823cc3cca0a9b0fa585aec6ff9334b84a98a12a4697228b11804f52e4c960b33063d87d2c2cd62e4a94a5c200410120c51052882bc25c9717b911804d92e14460cd89325c5ee464953a4b8f39834344de5324b870c8f62c1152384a9625c5b743dba244b84ae8e5f270972f8b1425c34cc60970c7b0fa5859ac46012f8b87028254c57160a4b1a394ae2e2d660c3b0b3d8e82a7b1730d5055d82d2c14d623009cc5c200410120c510b28823e27d170e1314194ba2e4b6617b904cc8bf8461a92a8b9505879ca65173461062348a2e2d66086b0b358292c3e96167b063d82ccc6a160d329f85c5ee413312f0b85058594c7f620d629d85c5acc2ee61fe31e298358a7a1709ed06f685afa6a170c1319994942e46c6095d1fd44a42e2d660aab0f5582d2c19960e3b05bd8e82e61a20cbc9505c2ccc1a660e130b29832f258170a4b04a58bfcc3fd61f450468823e24017179d04054ffce12a60d3297f9c202411560e1b11794efce2e4e09a70b3c8261247e70cfb0bd3837925be727e10bd34d7ce2d6608ab0f558292c199608bb0bdd82dec62e21f629379ce6cc2d653af38b59833cc11e624c89179cb30c19113cf386998b3ce49221f629a79c5ae4117209830bd14a3ce184a37329879c7b24161638d29fb9c282c3ec52f73840485acc13961f1b045d85e443f221e650fb187b24161621609cb9c5acc2dd6167b1ae9485ce2cf61e729f39c348c4ce52e739c1487d8a6ce70883043e499ce11c622a5046c4a9ce101217bb14148292c11a23bfc9a39c24ac3de1247385258e1ce139617909439c5acc11561eab05258332c2f760b7b0599834cc102623b38f29879ca7b67094b06954b6ce10ce35b38fe2837924b6717b91f594e6ce117617bb047185dcc16653eb386868daca5d67179d12704dace133226b38b59821ac14d6166b052582d2c3e96167b055d831ec3ec630b3847182ccc1a660a0b19184dcce2d660e1b0b3d83414666709530f3948cce2ea217d11c19828ba6a670c010bf688d8c3f02313385e885e747dc53e3384a5831aa5c6716b306aa830d413360b9b052582d2c2cf60abb0f39890ce13461f629c19c244c50670b330b7c880ce3f763fd384a587faa5fa70c0104d082a843d713bd387118238a57a7082f04468974a47a70a4b0bf54f74e182608c5067c4d74e43a61e7292e9ce90415760b4b05358266243a70da31ed04fb4e180217f10ff885ec442013ad385148ab4e18121fc90bf885e1c59a709fb1a69c365c49a71e9d056e4e34e101216b30491879cc2cf60b7b05258332c3ed61eab064485b84198a1f5896a9c5acc2ce61f7704278c35414fe0abb1fc982d2c112a265385cd82cd274a70abb1cc982d2c3ca622349e29c280c19792c53840085eec10f60c7b052582d2c3e963b129fc9c200411760abb0f5d8292c16960ccb0625822ac17361fcb1e894964e2dfa087c9cc9c5acc11760abb052582d2c2cf6087b1c48879ca75270abb05a582e6c43b922939f6a85e4279271fcb05c84b24e2f620a9107144924e52260d3305998354c14263f13865e8bc4e18760a4b04cd8877276270c4b045582f2c2f363d1385c08fb546a270d35051085e427227175306994a44e2f760c7b052587d2c1876179b13ae4984e1ada365c9d09c302477c209fb0bc385fc410521fc90b6e83794502717970ffd8319a40271fc906f24ff8e13ba0ab50641826d24fc734e306004ef8e2d7e0c6d0f5f4cf8e181208fb0f7d833ec13f60d870f4b8391c3fe236fd0f6e4fb8e3fe2291112704db8e18020e1d0ff885fc42dba0bc105b8832b4156934e38b60837041bb138e38f598311c148e0cfb0b7d85e9c3d2e0ba706f285b742d161ea491b1c30243df609fb07238e5f449c139639c7e8241252c708090b59829141bbe0b8b0f324d98e18020c09048e8f7f478c61f809131cb24466793c639b5e899f41b0e0cfb06238e5f250c709e106918ee8c12d236030bcc859947fc13ba384008e48c3f2216650471822ec42460aba92d1c361c2f0e0847067d827ec3ff61f9706cb828dc73793aa3840085d0c6c0639230fc885e442dc223230525821ac17320a1905c088d0c1c961f3107128252c12360b049191c200410120c4b04558948e42ba0b809c91c200413960bcb1091c292c16960c4b05358b9f24c4708010625830ec1702333d04888ce445e2217909211c278470470d23056c4a08e13960bcb0fe58292c16960ccb061d859ec14d61ebb103a8f70e667a1799192e87d8c73870b9904be8240c197921c38492879ca7d8717670fb38239c19f609fb05fd87e5c1b2e0c371cde4b30e3e620e2504824930e2e860e349c61c32342fbd28c385c0834442f2120c384f082b627e8708ab05558292c1696086b071d8ccf42f312343840082e04654237bd06254950e12f620749ca1c272c2f960a4b0fa5859ec153620750f324990e42e21f629d21c5e243cc92a43848187d8a6487) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b317ab8334c3ce60cbd07118af541875353786008302414e22d56949bc300418121eb3101b87e042f620a710b448a8de1c920a49056e83794586f168b0bae4d0de108e2dd70ffd87d0c146e0cb2901bc30243d661ff10bf882f442d121fc9041488f5e1bca3dd78ff982b725baf09dd06c38211c19f61ffb0fcb828dc10fa08c306594db5e2cf6097b052582d2c11760e3b1e2987d8a59af09dd047d85fec19f61ffb0beb8595c7d7a0cb297abc234c3ea6395693abc7d8c76af3511055d4ad5e106e2ee70fa1832ca7aaf0a250b9c4b55e3f02087112abc2f442d1139578b59832f44cae0c3b05058b9ca5caf1eb107128b5f24caf0cbd05698d6a4147532578604823ec3df60cfb04fd8361c1c8e1ff10bf887f4410e2168897cbc2b841ae937979023824124f2f08010404829442ca2341691cbc37dc452e269705018340c3ec608bb055d8292c16960e1b05958d79a4d2f0cbd061d8292c125616f0914bca85c1a9e1f8504878ec5c197a0c3b051d8292c1296092b048d8b69c16093b178b59838642e0a0e1b048d8292c1296092b0bf5822ec3cf6266b047187d8c3f4a0aa3191882be2542f29a71c64834ca442f223b06994f05e16a62c179f5385aca682f34e70fb1822ec14960e1b061d859ec197a23e713f3c38642e093be7856a828b257cf082506f24cf9e14e21f8091f3c7d4c2d660b730f394d79e5b4e090492f3c354c105a0d4f042e8bb9c69c216dc9773c277418ae08371d73c21f455cf0cb3067e822ca45cf087d1e73c33ec3f2d2ce7845482e4269cf20e70471822ec14960c3b10014839e13463b6704bd82d2c1c7620029db3cefe42d652b6797338cd9e197a0c3b071d8292c169608bb04bd8a59e790e08e298b3c21141bee0e1914aa4b99e7f4e0b5512aa4999e1c3217029d33c2e4c146208b30ff8828dc3ff608469a33c29c410e235330b444a19e19a60a2c9833c22a419e120679a7082b727f4f16b3071185a8c3ec608bb05258386c2cf635a70f394b69e1b4a266a9ad3c24943ea60e1904424a69e2d6626b31b538fa9e618e09b31a7d4da9e2d662cfb1d798248c2ee60b330fdd821ec12960b4b0fd587fac15760af90fb182ba4120609989393c8c9c764f30c7111d8ffca664f1e9d040548c9e1bba2cfb07118238c15760b4b043d82d4c1a652127840082024728e096106b085d843eee09f705c58d71c1bba33c70471832ec1576094b05a58316c10f616b3167d82ccc3ee6177499e3c5acc59f6177316e3c88ec166535c791638238c11760abb052582d2c2cb6087b0b598c31c1a660a0b070582832458f0c23065e830ec149608bb0fb189bcc4f5530c799bd8a3ea418f097b0f394fd1e100236fb124387d8c166a0d35045d85d5414960b81061d8325419793947840085acc610e1ec304e182d8c11760abb052582d2c18960b9b059a834d42eaa30749223c20047daa3f93072087e42408f0e2506444fe1e2cf6097b052582d2c133608bb071d88b72470f0a130fbe4f61e18960d4b052582d2c1176254304714c61e12f6093b1a2d4fa1e13360b9b1b7d8292c16960c3b0b3d82aec68b53c878fb185acc690f0e231bd54921e18962ffb06a54a21e40060b629843ca81c620e3307103a8238c4aaa08bb05aa8f242660f167b04bd8292c1696099b071d834d4520f0b55065e4c41e7fb620750b3d8292c13360b15059a4e81e192a29b49503cd7ec480d32078411879f42cfa0b3518bd8dbea480f0e230611832f457f60c3b071d8bfee14960b4b045d825ec79f52bfb8b598cfee197a0e3b1efdc2d2c12f637aa9afdc5acc7df60aa30701834d46ff2099a9f7dcdbec5df70b55069a4dbee13360b9b052582d2c2cf60abb1e7dc81d43ec52cfb92788bbaa69f70cbd13d58b9cc187528fb8b59879cc4de60a4b061d8ae2c197a0b3312488c10266f7167b04bd8292c169608bb0bdd838ec40e208e298bdc5acc1336179b052587d2c2cf60c7b0f398282c1465227b8b518268c68f52c7b85e48322268f72fdb0f39491ee10020b351fdd839044a9a0c3a9fddc2004166a0d3514c083904197a1f91070187f2c6e521f629addc84ec43760a4b04558fb544d7521bb84cd822ec4de62981177549aee2d660c3b1b9d82cd41736179b05a587d2c15760c7b0fb1834cc16660a0b05018ae2a6e770801166483904197a1f9105e587f2c16960ccb05cd87aec1a6a0e030fb1484ee2d662c531fc982ccc11c61f630bb9859f44f55223b8bdd821ec58770a4b05a5830ec2cf60abb162d4c0ee2d461f62901dc308c7fb70b1512944bf6e2cf6097b052582d2c11760e3b180848f6e180209dd0f5987e045fa609a1055085f0c11721fc5062c4bb6e3f463ada9b6dc7e8c55b63adb9c6d82b7255b70c0904ee87e8c1aba0c2916d98316469e538db8b4e85a3251b716b9065c85a842d213f5b8600827743f461f81043e859e41586355b0f52822641b09355b8f8c85e843e720b8294adc300413ba0acd066682ff464b6174904e0823d414a9325b86f987aca44b70cbd055187d8a58b71f631a2dc5acc134616a30f398c1041979205b870c832f27f370c091b4d85a24188e0cfb0f4b87a743db9239b853885d727b370c090beb8b26c4fc1259b84ee87acc156608b3044182f8c111608329b4dc30043df617870bf887fc42f6233809e4dc7b843f212c9b8604820dc146e09fb0ffd8365c108e16dd041485fc26e3708010ff28906a76373bd30f394ac6e106608b2998dc30042d820d310b4e830426a370c090fe38209c19f616fb062382e1c3f4e1689130dc804c2fe13a1b994087fc254370c090624835243fe21edd1a0dcd3842f0d241b868a8bfac186a0d8b05cd8df8443d52feb86aa8c7aa6fd708090b59830d413360a4b04558336c2cf60c890f39836c411a60e2c98f5cfbac5c6521eb9de98b8ca7dd7329d061a4bbae4f561f629b75c2004101216d9046c8258410b122eb84b782dbc2dde1eef04f78343412260b8b15b582cca7ed72d51065e4bdae18b20a27046b8d3ca76d716fb057d4adae2f76) (ReplayFast.packedGroup 6 0x51418fe09d902c283080905e582aac411d5e418b598352c7bf62486bb20c20041012324305c082da42f323f430535832247daa0b4b0b8882f2c2f215c419789832f44eba3ee11b555510613ba087d054995604b7022ba10405897341c6e0937069b833ec2df609fb06238275c170e308123c0c5fc46a6e0832adc0c30042fae0a37067d87fec11f609d7042387e042fe20a710638820caab030c0104ee87ffc5dce3ab7125b822cc13f617f10fc0830dc1a6e0a7106d082fec6aa2080b04bf8239c3f8608fd0b5a8238c752609bea940ce3f43e0962818fa1832cc170617d7067d8255a990309dd0fff87fc41b0e0b870fc38211c19f616fb05fd87fec3f2e0b470b33824dc11ce0a372980824343e1a09bf1a1b9580410fa0d83044187ad2a6030b732e8058c0613ba34372b008dcf2ba031eb33280827cc1166550185298c8baca030c0104ee85d24840234372b00821f41b0608830f5a82acc2d6a46010b499d80613821e54ab00c2a4c11860ab2a300c277411ea0cf5040582a4c2e66087d3100c360c2d6942018fff826fc407624f71917530062e46080aba00c7a4c17f233b50f3c510065c3e1ff106c382e1c2f0e0cfb0b7d827ec11f60b27060b85c5c192e1f9705a38329c1a2e093704338365c6dfe0de49cffc348c11c622a5056c487fe1a4608e3102f85dd26dff08011a7f826a41b520e2f05d7821bc4b66166e9a7fc7ffc67be387f067f82bfc2ebe0e3f0bdc834343d661fff1a4f87a7c16e621cf16648e9fc64fe1f9d04f98387c18fe17f905098308c2cd230aa9d3fc5d243ec2243e993fc7acc3e4a1e7904f982fe268ff1eb305f985f6270ff24cf048685ee410023dbf0bf28205418ee088f0bcf824fc2e7e3e5e9edfc5acc557e0ae3053982bdc2c9e0b330bdd821ec14960b4b045582f2c4f3d2abf915f8f4fa657f22dd047148afe101216b30522835143ebe179d0ba48adac166617e311cf8202c3e3e17f90b34827647ce60d6e9e9fc2024547e1f7704278c35411761ebb05258332c11561fcb06448fb5459392a3f8bce85d243ec20b7310e78b324487f1fff06118238c1976094b111d8316c2fb60b330fba8284c153933df8400830043d661fff06a78377c17fe0dff0b7f827dc197e24cf048687ee47f6e328f0bce85d2415ba2fcf0fb085f842d16175d05b98294c49ee1f8105388a73c18461fc104ea87d8c490e0b8105d6832ec3d2a0d8d04a585e3456a93e5f8bce820242e921f6105b98d7cc1912285f0fe18202c2fc60b331f6a8fe7a50bf08e305ba8817e52520cba9fcfc21ec16960bcb178749e7e2f3a17490fb08ce7e7daa1f9091cfc27742fc6091307098202c2cbe1fc30f668238c6aa208bb043e8292c3ffa2590954fc5acc1876167b0fbd8b7c41979349f8fff833fc15fe175f071f87ee4463e087b05a582aec11c60c2305b98873a463f0b3306998384c49ed351f8bdd821ec14960b4b04558326c7daa1e64970fc5d442fa21fd1160f4e87e118a36f1063a821d416993c1f9de98873a583f08011c3789dbc7ede2cef19f788dbc2fca0c15041f89fbe12260b3313888253267df16b3057187b8c13c6167f059987eec10f6094b05a587fac3eb60abb057c825341c9a17a50fda829d411c52cef853f8244c1666087b05a582aec3f7230d49fb7c367c133e089f11b749dbe100209a90bd488ccc155d236f86868b9bc72de17b9127b8885a72df17b910b78384c5b8d216f854f8284c5b8d2e6f840485acc148a09450b2f87c7c122638aa9e37c849c2d7e1ebf1d298de0270df0d4f06ef82ffc1bfe166f04fb832fc173e1e7f0b8685ee44b5d23af8fbe87be42e761f4b060d496be10020809109787c4c18460a9516978f61c11c608bb065d8292c129608ab0b2d8356c3eb60b3b064482d34129a1f7d0f8e826342f9a1fcd06748a73c1c1a089105c04b4be1846322f047182314545e2df69897c252c2ef5212f927b8c8bc118a0e2316fb8238c545f21810bbd4c8be101216b314e787d8c11760a4b0455859ec3ef60c891107879ca5f9f16b304338365c1bca0add05b98309410ba29cf1ae7c7d8c4dee33a9045d4a73e44f616b298e7ce84c4f1d21cf967d8b05a7d9f1eb31f078dc3c13e608b29d67c2dc42fe12acf8bce82b72659f3ed5123d48b3e18020c7104d082ae43d4924cf8bc3827ec5d6528cf86008302413ba1eb30ff885fc417a20e490fc087b7449c20c710f4b827ec19f60987041b8bb9c188e0a2706d3832cc3e0635f704b987a92649f0c0904338319c13f61ffb0bc385e5c7435284f9fc78ef8413f6398e9fc7c302414920b491f7149e3e18121eb30b448f66c188e08b3067d87a5c13e61edc9cc7c7acc106e0df304594863e10021f63124382aec17020b4b050c89442651f080904f78348c64ba08e304f0822ec149608ab1047c32247daa2f0f8b8882e426e1f0c091287827ec2f0e17f10fe4820a41bca2813056e4943e1812086706cb8379414520adc9f07c3024106e0a3704fd87fec10ce0847130d4883e2e4a3df69e07c30242fae0837051b833ec13f61ffb047d8311c192e0d97042387fc42fe20e4911fbcd4dc7c593df78b2e87c2a5bef17131d554d7de18021ff10bf88d4dc536e2ef7055082ae25def0c0104d082dc24def1f630f858bed4117532f7847d8311c7da61688967bc300471ee0c08927bcdb5c40ed38f78438829c42d120c470723833ec13f60d870f7d8daf43f013377860485fc41b0e0cfb06238305c2e2e168906c6825741b593e77867d85bec3d2e0a971f164e9de3fe23c770bf84c9de7da617d10b444f1de1812373718404d1de138a0df8923bc32241c4a3d00943bc5fc44daa0d84903bcaedc4f6d3fb7909387efa5f6f1eb304b9884724f6f3c1711db4eede68c216dc95dbc280c1a06275691dbc9cdc72ad3db7840082cd41682179892dbc7fc46a6e17f094dbc30041812168905b882f443d0e3b6b0fc04eade13ba0d870423833ec3ff61f97051b8eb9a496f09dd047d85fec19f61ffb0beb8595c75cd37378fd88955a4e6f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8d3d78879dc1b7e5d41064f517c61802083529789ebc43f021fc10538905c491e24af12d7899bc410da0d773b2085a7acde309773b2082a7af5e35771060456bc62cfe086d05bf52bc62cbe086d04af54bc618021fa30b4682f9c102e0cfb05fd823ec192e0b970fc088e6c15b958f1847d8f9dc15f548f186bf821b414fd50f186918200411c63d87055d82e041696096916d455dc611f61efb067d827ec1b0e0a670f7382b9c3fe2165506248e172fae30cfb05f385a32dae31f4325f0535c610020b8138b88dd541b3e099f065e565c62fbe083f0436830fae2e3080105c082da42f3141718b478263c10da0b8eb738c20242d660c8904a285e7c3ebe1f1f3670823e2d4e34401299085ee4c4e15271989990682c4e375b105e887fc41b0e0b870bc38211c19f616fb04fd87fec192e1f9705a3824dc3fce0d97051b91ec4499d5fb18fd185a32df6308010404825842ec221ff0f5b51ec613ba7bb18bce92ec4a762087ca5d8c2a4c5742080aa9d8cbedc3da6343718a65f6c613ba09d3065982a0c1b0975b1a0d082434f74261a13a3087ff491c20b3130d8946c610de4d60b0d8c2004101216b32a9885a0412c20d6105b0822243eee0af73c58879dc3e863c0f06598bf6c49060a530f6982e441aee0da505b98a73ce1a21e72bc58c300418121eb32198829c42ce21f812208823ec1b6e0cfb06c382b1c3f8e17d70ff882fa4eb220c490f7987f643d6e17452a2850cc61aee3c0f3ac8835544836169304bb554c62d667dd10f9e82b8c2dc61ee304f1829cc2c9e0809221882efc3e863c0f06598274c3da6441105bf9f7841b3e1fc12e188292c11560cdb06448297418595c3184e5821ac2f320b69195082ca459394431860092f4416fe0a710fc0823ec64ae0cfb0b3f8361c2f4e1ff106f285d44184a0b05070d8292c1a2a175b04a652f461aaa0a2d066d8292c13360d34bee8d57446102167104fd85a5cb9c155d18b599104416e656d10b398213c93a330d538e8c22ec15760a4b05a5822ac14d66ed19f6a82e6414322082ab68c20041012475104c0831442ca21e510f8489e5c121e1769286885a3c3e863c0f06598a73c5fb60a530f6989104171e48d184929c34618ba26f6a868d0344781e7590a068c5f8c2d2616f904c78286c3e2a0ccb046d825328ea308090b5999144148a0e4504a2835142f3e1f1f27289f78412be1fc136709c54414be1f431e07832cc72920a5318355c546781e759106aa85f8c19f21feb1144834d29ca30c01060487acc14e21f81047d833ec1b0e0ac70fe385f5c3fe20be93ac8831243de61fd906b7951463cd23e72b228c2004180279910bf287f94182a7d910f69829c43f0208fb166b8c95c19f617df041f8361c2fae0c350ff89d6441b3617510bf198e4612961f5b04a65f646e5c21ff10ba887f44ebc1759197b082772ab231f81056e8d18411f579918600830243d6648910fe087e04fbc208fb192b87b4c19f62cd706c382b1c3f8e17d70ff882fa411661751062485f8c3de61fd9344885afc193e1f6f0f3485d141a46322f127b82a54475d689194e78fd1a91230c01060487accbfc21ed3053887e0411f63257166b833ec1b0e0ac70fe385f5c3fe20be90459831243de61fd92c8891444d9c216b31fa385e6413462f2ca288c2a7c4d3a096eac88c327cd9c208010600830243d661ed30538832cc11661f810fa187bcc11f60c9f067d979041b0e0ac70fe382e043fe20be9062487f643ede29cf06f085d141a462aa4a208c5f443fe20d8705c3833ec2df60b270653879e43d260bf8aff0dcf84e5c21ff10be885a7cd9c254e10f5f87d0c781e4be1aa80832cae7c316b317ed879cc11a6322ebef0c30043f022f4905b85378613461f0abaf0c20042fca1fe5060a820fc187e66e10bef87d0c781e0cb305598294c2fc60a2d04a68336cadc30a4b0bad59b862d660c351bf58266c6df60d0b19d45cb861b0e1787067d827ec192e5ce186cb88472d9c308010bb482da46d0154e184008c90c7e86179905c08fb84659d48e1860085fc41b0e17870423833ec13f61ffb047d8305c2e2e0c9706cb828dc3f02179d056e85d74a6c31ed32eb0822ccfac3169306c6575863da60bd505d653586100216b304d4836a42f520cb70bfb838bc175e6261059885fc42f0e09fb04338379416e60c2504cc821ac14d60a4b05a58386c2cf60abb132183412c4c3080904cc821ac149608ab070d8de5ae8c309dd043e87e5c10ae0c570b2b85e7419f616fb04fd87fec1b0e1e97054b8391c2ff61ff111fb85fc2cf430b3d16a9836faf74309dd055e986841526179d21d08f03c116543a1adc08ae84101625cd071b824dc1a6e0cfb0b7d827ec188e09d705c38e9dc8f021ff0b0d0c25cc3d6541a186008302413ba1eb3150d8c93c67c60de50fc08933c3fe217f10be88392415420c710538893843dba09fb0f4b8265c3d8e0c5705eb833ec2df60dc705138369c104e6f21055e8bb9c19160832b790c27743d66087d147082fa43de61fd904b983164459e1683146754c8618020c090fff833fc15fe17770fc7836bc2ebe0e3f0bdc988841bca17a70433833ec13f608fb0fcb85e1c3fe20bd10be8839243fa21f810f4f831fc3f82088d0f59825ccfd825440b110c300418121fff264085d4417a217d1072487f4418921e9f063f9b3043f2e0857062b8595c19f616fb04fd87fec1b0e0ac70fe385f5c1c4e0ba706eb8391c178e17fb0bf887e046a6e1fc10550831c42e1a09dd0f599c704157a69c106458ab9ad3830833054995602e3831eb32f608322c10667ec18ffe9d902bd831eb3045985f8c12e61ef30fff82fa43fb20aef062c85d143cd222cf0f7c8328c3fd621810fb15b3063d66170d04b9951043ffa6d412c605e30650ee1ea4ac60c300413ba1fff39a087d0c190609bf2e20825fcba820afb06fd85bec17f61f17054b8385c1b1a0b5d0f565cd0618020cb30beb833ec11f65d41a8a087e02da830c0104e987b4ca2821f81047d82bec19f616fb06c387a1c759d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd0fd185e74499e0add2b9c85d243fa25ba905ea821f46aa243190b4655ce618020c0904ee87e8c18925639062c9a4e4b7520bd50f5082e8410fa17a3055c87a9450ee16790fc98202c1bfa17f8b49cca56c1a5a6e391fad8214c3d9a080b057a82952dc7335510bc987b32ec73085305fc558e63f4608110b46518e63ffe083504ea96ea42f5a178d0fe887e7419da17490b6d87b6c14960b4b0b3d82aec2d661e730bdc82d745436090d1219540e618020c090fff829c43f0208fb0f7d8c95c19f609fb05b98361c2ece1e970b6b838dc3fe217510be883924ceb20cff057f85ddc3f1e0daf0baf838fc2dfe0c7f3d6c87a7ae3b316b327ac838cc2f76087b052582d2c2cf66719055d879cc1a161f62bd6cc5ee4d1b15ad984ee87ffc122a3551043e8314c3ffa25cd168887f0c15de1e690ba288ebc3df20cbd164885faad1b3088d37ac8308c2ed20a95047188e1c5e520cbab7accc8bc9eb316b304a98db5c3ce5675984ee87ffc15ba24e1042e832b4121a5399041a9ee6410fa0c530ffe881ac2f721fc30471822ec19760abb05258252c169608ab0b2d830ec2cf61feb053587b6c10f60ced0b769fe64b8b26259222c85cf43eee084f3768589662d660ae30b71838cab8b308090b5982914128a1f1f048982be288b308010b59879cca0b20da90bd48a3caa0b30cbd05099016612a60e32bfccc20042d661fe5040a85e7c127e173f1bd587fd2f73309dd1aa885ad419fa08fd103554e66a132519934cc9d664197e083f06b685f7aeb3365990b3791662cb33799922ccc5ee4fd3179998557835b4115d699985ff859fc1ada0bbea8ccc377c2cbe0d6d052f5fa66e1320c53103587f0c11c608bb065d82aec1496094b05a599c643fd60a6b29788b444d13278990b5f8327c3ede0a13047485d143df1789986b68daac153d68999b5582e7a91330a9511c35c26618fa7f18a84cc37fc1b7e0d6d053f5fc662d6667190525822ec3ec616a319fd59c662d660c3b0b3d87dec197a1e73055187c2c553e2f56a18cc2c8c70b97d1984ee87accfdd20c8b043e831f4b2316519860085e9c79020866ac8cc30043d6648190bf88361c2f0e0cfb04fd823ec182e171704338365c3f020de5055285a2c1b5a17ad06c682754f832099d056e5f0663ffe0cff057f85ddc3f1e0daf0baf838fc1c3e09bf340cc2ee46b2148198600830243ffe0a710fc0823ec64ae0cfb2a748361c2f4e1e97065687fc41bca17d1072482a9415ba0e1f067f82bfc1b5e175f071f85bfc18fe1e9f05dc8244c1746170d111d87d8c1c6608bb05a98f242fdd30c01060487ffc17a67f692a7482f543daa1f81047d833ec1b0e1e970ff885fc41c920cad056e85bfc18fe0d6d04df553a618021eb32dd4833ec1b0e17a70bf88379414e2168b3f3487e02fed30c010f5987f4464ae1ff10fc08361c2f0e0a7105ea833ec13f6171704338f3842f5943698f5987ffcdc920cff057f85ddc3f1e0daf0baf838fc2f7242c92be4946a4eb52526904b9919a2fcd30afb06fd8c95c2df60bfb0f8b8385c5299466984ee9f6a4196608b3067e9d1a410f95269860085f5c146e0cfb0ffd823ec108e3880ba34c302413ba1eb30fff9d644196616930f7987a4c19065ba9067d8361c158e1fc70ff882fa41892170d0fec8a18c15dd5ba98600823ec182e17170fc08363414e20bacbed4c27743da65b812314821f2eb531f97062b8595c19f609fb0ffd8361c1c8e17fb12db546a618021fff04bf9868416e648a90ffe972a42fae0a37067d87fec11f608470fc087fc43f8217d10f4f85c34ec815ca98fff9d6442d260c7f0436826fc3e860cb3052985c34645d48a986008302413ba1eb30fff968a48c52087d0fcb8215c2cae0cfb0b7d87fec1b0e0ac70fe38375c2ff61ff10bf887e042ea217d1062487f0418e21e9f0419822cc2fc61ef305f487f6415de1e690ba287be4bc5317eb0ff58292c12960c4b06359c5c28c530a9321d0822cab4530c0104ee87ffc2fae1fd7061b96e0419f616fb05fd8eadc496e1f97049b8239c3fe217f10fc0821f46aa21fd106d082a4c18fe080b0436823f42d6a09beabe4c300418121fff0724835243fe20d8705c385e1c108e0cfb0b7d827ec3ff608fb060b85c5c3f2e09d704138219c146e1f8106f287f04fd92434904bf5fb2613ba1eb30fff829c413e60bf329b082acc10fa56010b7e826fc3fb21f0d287882bba85931eb3042082f443fe20d8705c38211c19f616fb0ffd87e5c100e0b47051b9dd242e9209f304ee82acceb225e49043e5dd263ffe1f610bf082bbc111a0d2304718c97411760a4b11918364286931eb30fff9152419160aa51a1b8387c6b2209bea2a4c7acc3ffe1f9d04f9831fc116675910436820ccc60209beaf24c5bf452e96e4984ee949c4121a444905e887fc41b0e0b870bc38211c19f616fb04fd87fec192e1f9705a3824dc3fce0d97051b9eec288937ba130d082dcc2f3a17b92dc45c1262e820acb0b658292c129608ab06e58ce7a9f1309dd0bf89238445ce0d86a3c4c5a7c10da0a9eadc4dd184100208090b5987acc3ffa48e128d88f03c166275910b4987bcc3d264489324487f94182a0c77044785e7c127e173f2cb8830fc3e860cb3052997224149608bb0fb18268c3ce61e7b05bd8252c19960adb0f559d222b913080904558336ce9130c89052e824b2c91345f130445122618021ed30538832cc3f021f433d7894bc2c1130c01040485accba1216e304f1829cc15ee164f06cf963c43f021fc12e188292c11560e1b2184c3224fa130e25058257426101251090f848213c82e20b8f0fa1832cc539e2fdb052992344488151098600820242d665c093e0483914128a0bb70f8f8297c3e8658f1065987e0414a61fc1367082c1466223948be04d77c4c0115c09860087ddc61aa099f045d82aec14960b4b2c788312c14d61f810fe09c5c2c0130801040485accfbe2096106b0879dc1aee1f4317ed8920c19661e7305c88a73c18ba0a5306d289bdafbe36d712978577c61802) (ReplayFast.packedGroup 6 0xe3b35ca9a6543d3d50558600827743d6609652b00821f4eb220d830fa185a4c13e616b53b0085d22d72b17d106e287fc41b0e0b870bc38211c19f616fb04fd87fec164e0ca70433828dce8020de4b4cadc5c4173209190bcc85da419794195841291252fd2b0801040485d843d6e09b7069188e02cd2b16db161d87b6af52b28db060056a5617fa6a95857e82aca952b2b6b118f5ca56109e272706a758a56100209a92d525f2562d5e1ebf04af82dfc171e2126aa4ac7e8c176a168ca24ada9c486d25b65278a92392912b40950bbf87afc1ada087ea04adbc543f7e086d0f3f5bc562cda3be2a78add054a5ca6ae537f294c54ac2a16af061f8257c16fe5d14a98ac377c17fe166f065f974562e1a1fb906049a4541c921ff10bc3827ec10ce6214b48ac7acc842a0de50bd38319c19f61ffb064b85e5c15ba09730bae5585618da0aaf0b2f820fc2cfe1fb90b8694852e42b223b07195485616e67c14b10ac3794842b0c25320a5f0562d66322f06a98794c68f574158fe89db943fe16415bb7287fc42fe20bd10be887f44a5ca6ae52f729f7843f8257e537f2c27dc12ee0c6d06bb55f96e7ca177f05b99ef962d66322f04698334c68f573e585b99b7942ea6322ea1f2c7ad4156a0afd0f2a5b79610fe169f04899c7641bba0801054a8308c5d0608e305c0832ec19d2094b059d88e1abdcb308104fd85a5cb5c976e586c385e1c19f609fb064b96b961b2e2fb6b572c37fc1afe0c6d053f54b961a9e098f063682e3af9cb44e52a72831b4183e58e50677553962e3e58e504f75139611de081f2c72c7c4440c26064a472c7ffc19fe0aff0bbb87e3c1b5e175f071f85bfc12fe0d0d0fdc85d4c16e6322eadb2c7ffc139a75a93152829c42ce240652c3283794184a6165067f82bfc2eee1f8f06d785d7c1c7e16ff0bdc83434e8c96165ae3282f443fe20b870bc385bec13f60b47068b8365ce54a179d060085d2415ba09c1055685cb4199a5ba4ae32df464f9f2179d3ffc5d19616e616b319178254c16a6347aac32c219cca3209fb05e885e1c3fe160659f6a91e9280cb0be70ff3833ec13f608fb062385e1c6a6e1ff0a3d2c348c13c24aa4add2cd4cc151a61a10fd19f3e42f3a0bd10ff88361c170e17870fc3833ec2df609fb05fd82c9c168e1f570f6b824dc1b2e08e70f3c85d2415ba17e1141a832b4f73208a306298202ab54b0da915e95aa9665d20beea552cc974172172a5926785e74629962a58fd185fc41b0e0b870bc387e1c19f616fb04fd82fec11f60c0705838271c1b8e0a27059385a9c1b4e0c170b8b8325c11ae09d705a385b1c194e1667068b87b5c126e08670ff38365c11ce0de5061296d14499e090d27e298684f9f2179d05e885d243fc2168d060082774f9f2179d0bc082f442d22174904e085f843d820c59321282eb4f73216b506c6821f43d9a0a830f818214c157216793c605909613ba1fa30f6a821f42f465fc50f52832641b0a16790fc985fe2bf8b1f25054c82ae29f8b0c0104ee87acc3f460a53064582dcc2f3a0add042e82cb4115a45c505e885d243fc209c10b4685ad4f7323672a2e2c30043f0249c5041a9a012938b16b33da294664a13269992a6285f44d58a0c53040587f0c2f725cc504718feac11756ac584ee82af43fa61f25366282ee417465cc59ae785acad98b081f0ff7835b42e3d54c584ee85d24ac7260c5055e87f4c3e4a16850f4885e82c18b09dd0fd1821f42fa61e7906f4827e42d1a0c53067a8202af68b1fd114ad56d16180209dd0fff833fc15fe17770fc7836bc2ebe0e3f0b7f97114137e0d6d063f87f44b48a1f9d0ba49b8e410fa1ffd0be9879e4ec7217b90f4f9e9143f021fc105869d902f48b08412642569163ffe524505529a0641c3d5245be7c87e7410824c850ba457116106a6e852a229f464f9f154458f598210417a270450bd685a2c16b948459f6a82e42e08b080104ee85acc3d661fff0f6a821f418fa6185060582a942d160e1f06d682ee41b1a178d067685b6c1bb60a4b06658312c1156167b18be829ec170223410f3982d4c1a320e3306098b95ac30b0b5d06d6836343f3a6e38b742c7acc3ffe0a53064582dcc910a0bd13a4283634d90a1ed50fe983434645e1f2505dc8387ad90b0b5d04d6532163f727748ba42c27743f3a6e39042a821f43daa55f8b442c361c2fe148858600827743f4671050bf88361c170e17870fc3833ec2df609fb05fd823ec182e1717064b8345c3fce08e70fc08275416ba09ad06c687f443f3a6e39043e8220c2d6a1eb506ca87a32e20b0c010604827743ffe0a710b3885ab43f0208fb057d8c95c19f616fb063f8361c14ce17670b6b8375c3fe21fd30ba885f441c920abd044187a7c2d6a09132d6c87952d00b179d32fc9ffe42fe20b871c3593fe2fff30c01053882ab4ab214ff98600827741b0e0b870fc38933c19f616fb05fd82a3411f61667047387e0413aa7b99043e87954abf308830b5a597e63ffe178d0fe8833b43fe23ee30f6d8376c170e1787048682d2c199616fb04fd829ec168e0d1706cb85d2415ba1f610596951e4159a17e307195f3e618021fff281c85fc41b0e0b870bc387e1c19f616fb04fd82fec11f60c0706e38289c164e16a706d38339c2e2e0c9704ab8235c168e0ca70b338279c1a2e09370ff38365c11ce17570fc082dccb0f27a790bce9e2e415ba083504ea82174b752178d0fe8833b42e9216db0f6d87d8414960b4b0b2d859ece4f17a798fff82bfc1c7e5bb90b7f5c9e62d6624cf04869fe64a8f25bb9053982bdc2c9e7878aa3cc353c1bbe09f73c3cc7ee4c28158798b5987ffc3d8609c3067f8933cf172090d041a8275412c65ba9055d85e3416961edb067656ee610021fff3cdc836a42f520e2f06d79e2e4106a09d52dd485e3419da16db05258a3caf37309dd0fff92ae42ebe179d12679e2e4121a083504ea9ee64b752087d0bc687ff43f720ced0b6d8d0443db54ab984ee87ffc8c7278b904df835b418fe1fd10fce9b8e410fa0bd505ae85eb2f173))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0904ee87acc3f46168906238291c1c8e0947067d85bec13f60bfb044382b1c114e17a70f4b85c1c3d0e0e2705d382a5c19ae17270be3831649ada0de50f9282a94ba5a0b71056e85e04154222cf04f98c4442f460abd06f4535b63d6609653f269ea54636a0adcbcb6c5acc3f7270cd22e6936b4168a1fc535969e9b4925a466d05c5991b417865f8d0b77519b61bfe54e4bd36c7acc94da1ff32636529b61812168906238291c19f616fb0f4b82a5cf7594c6d8604820a440ce369ab236c3024975a168906238291c19f616fb0f4b82a5cf75a44e53e729f93415ba175d06058c31c7326303abdd6c7acc12e61e9d1f1652eb61812082921d68b34c6d3543ada2729f394178a0b733646536b618121eb31a8d9b2b41bca3f790bd387e9c10ce0cfb0b7d827ec188e0dc705938341c190e16c70b448e9dc14b2370f2466879e416e609f30b8e9aa34925a6ccd359696a32d95b0c090fe485a24188e0a4704a3833ec2df60bfb04838221c158e08a70f4b82e9c152e17c7052c974b415ba6a8d359687a74925a6d2cb596c20242d660a4506a28377c1ade0b8b2fc6574b6586e1eb2b696c7acc2e3a09f33546825cc16e66ccd0f5283214f519492d8404822243eee09f704bb826dc1aee6fe505c582e8c74a61f62b316c30243d660d8705c385e1c19f616fb04fd8311c1b8e0a2705938305c2e2e1f97046b8275c1a0e0c870b638209c194e0d1704338365c2d121f492ce687ee4879a0de51b87832942e3a0bf3052c9c6348b9a66cd04fb82e2cdf6143cd84b29f93415ba085d156d87f14fd2a66cd22e6c59bc17166294ace6c21c412ba0add0f4e87acc1b1a33773f26826b41bca09730f6a95b36114a1fd2b366c2e343f72734d0f5982964e19a78cd1b8785c7417e6718d21a69b3362d660dc306ff85bbc171609e110ff5e336168a0965342698332919b1e9d1b875c336197e0b8b355258336101216b321a687b0c1386091f05b1881843e221ebb06448fb5419961ee11e495cd363d660ca5156d88f5a869b6f8d05a282594d09a794d3f2682b7455b61fc52a725e5361716464d3f2682b7455b60b730fe282f14f9197e4d8ff987acabc9b16b30f39859ec5fb60a4b045d8c0ea8c9b09dd0f5982dcc1be61ff3056e8233410ba1f95043e87ff4a89a16b317ed8870aa89b16b317ed879cc12a629cf137b5a136101216b306a28377c17165f8d16d9835babf1b09e11cff5be3618121eb306f28dc3c16e60c250452828a455a60ca504f982fcc3cf20a5938c6916342cbe0ddf04af82e2ccb1b0c6d234651636f51a54e53e7282fe417167e8cb8c6c300468fe0bd90f6083042fd1b080910e78d7cc42de0c89118f87d146a3d468d95b58e44af51b6a8d2d46dca34a9c96a8d9a3f89f8c1821728d85c5912344fc608313e46df39489ca6c8d90e788bac5992216f05118b552891b0c1106988d1fc1bf27ce506f4831f4439d608d8404830242d660a890f449065413160d8b05c582e9410ca0a650b3283434d4aa610d06a78377c17fe0dff04fb879cc2cf60b7b05258332c13961eab341a5a43618120a4905a4825249069610dad2a9b754ffaa723521ba93dd4941a5a0d290682bdcacea0bbead06c32dcacea08aea506c31dcacea17dea906c2024181209dd0b5991bd4193e0a5f0f3b879cc2cf6097b05bd8292c16960ccb043585fac1a960e3b0f5583224e7ea17e320ba87fc417a21fd1052485afcf7421f133cfa5cfd6181209dd34fa87afcb0ca4d350ba882f4414921ef93dd085da4f3eb087d0ffe832f2d3eb0801052e97bd4fdea0b8104a085e62fdeb09b1337a57bd610021ef905b4836c4170266f584489acd28deb0801040485acc3ffe567504b0835842ec208890684879cc2cf61e7b04bd8292c12960b4b042d8796c10760e3b3fba82834181a0d550f2e5fdd62d460c631ab0832f29eeb08010f40826042c9e24410487859ec12f60a4b05a585fac1c766d74a1bac5f443fe21e9320ba5b5d6181209dd1cc58f2ac2fc60b7d065e87ff410fa41750ff882f4414927ba0a0bac2e1c108e16fb0ffd824dc146e4c74ab3ada2d488ea1ff10bc3969d613f66a758ff39525294eb0af90bf587fac1496094b0625830ec18d66994a63ac2774eb22087d15d0881aa88eb08090604827742d66175105e885f443fa20a493dd0821f43ffa62b536da825141c5e179f0f8f8597c12be4af131da87c4c7e2563b5857c87fac12960d9b10ee5b6d62d661eb3315a879cc2cf6097b052582d2c10d617eb06a5838ec9d6a6ab50bf19d64412e63c0ea75ac28bc113e169f054f91e24197a1f1517f55aad610021ef904d49cf54d32962b58b5982b8c3dc609e306cf859fcb5e20af9050d8332c11b60d1504a65a2d6181209dd0f59961949a6a0bd1072487f4414927ba12934821f4eb221ef304b9912249f116b35840485acc3ce61e7b05bd8252c19960bab0f558b1ea9a6b1ff106c382e1c2f0e0847067d85bec13f61ffb047d82d1c126e1fe706cb828dc104a0de50bce830043d660add0b4592ec4e54a33e727c45c8d6101216b30f618270c2ce61f77042782d8c11761ebb05258332c115658358fe59a0d6593a0c88a41ac7fc4170e16fb05a3900d6104a1748bfeac30243d661f97042b9d6a419f616fb06c385e9c3d2e0a97151b87fc2e7ab08010bf287f942f3e59713370830fadbab0a8d3b6a87e5c10ae0c570b2b833ec2df609fb0ffd8361c2f4e1e97054b8391c2ff61ff1149b85fc2edab6f5506c382e1c2f0e1f8704238d0dc19f616fb04fd82fec3ff60c9705a38599c10ce0d970473828dc104a0de5282a82f4418121eb307248292415ba088b3ed48bedadeab0c0904ee87fc42fe20bd1072487f4414927ba1043e87d0ceaaa0cfb053385d9c2fae1e553100832caeaab0c010f59823ec188e0c971a9b87e0413420da1372a82b742eba0a8b044598a02dcab099706cb85bec13f616670fb3879542d695a559fc7949c2d4ab1fff067f82bfc2eee1f8f06d785d7c1c7e16ff103a859ec12f60a4b05a5821ac1a96) (ReplayFast.packedGroup 6 0x94b05a5822ac12d6167b04758316c19120be1056c85b6410b20ba3321185a7c16e61e9d0474879cc15ba0b25042e8aa7ac8470801252185c743eea0b4119c85208e100208090b47879dc3ede1ebf06918238c11760cbb05258252c1156096b0b3d823ac2d360c5b064482f8415b216d9042c9e70c9486171d0fba82d042efa0994bce1c5acc193e0b730f4e823a43ce60add151482c943ca6085d137b53b0e177e166d05bf55b0e1b7e166d06bf51b0e4f020c00bd61dc90c2f724cc3296187d7cae8552c3be618213c424e0dbebe61d850ce2864a95064f5330e100216b30bf287f942f3e093f0bef830d46df6099b05cd85e6c14960b4b0fa5859ec15760c7b185955d0e176a0c0106049950c2d120c470723833ec13f60d870f7d87fc42fe20c310fc0829c48d1a095eb2a1c7e8c6d3609fb0ff385a3477c14943ae9683792e287729510935450e55b60adcb0a1c302414621ff106c385e1c19f609fb062387f9c77c21689252185a74bf614a4385e28dc3ae48716b30f9e82b8c2dc60af70b2782efc146617bb063d8292c3e960c4b0b3585e6c100217b92821cf6dc17320b810690834d2bf0716b3357e98e0c15c616e305df859fcd3320a33063d87d2c2f365383868a82cd2c70708012ac1826a41b520e2f05d79e6644b6555838bdc9160acb070cfb3a015160e100216b32a019920c912a42830bf287f94127e17df041f830fc186a3a5304cd85e6c11c60a4b0fa5859ec18f60b33069985dcc47654283be4a8849c2d7e0dbf1d298f1bc783d548387118873ac9070801060083024e8060cfb06c387fc42fe217510438829c42d120e4704fd87bec3f020841041890c0c2fca0c150bef820fc113e0d6d13f750c0e100216b32e0194264f4060d6d04bb82a7c16e6223b14e7979043ec60b81045d85d5414960c3b0f9d859ecba7a1e73065e8254c1c260e32bd01c327c2d7e0913111d838cc12a60b530b5982dcc68f55c0390938327c1b7e4a94ba01dfff418115403860485e7c3ebe0a5f28cc8597cdbfa4ffd0bf88361c19f67ffd86238231c8bfa1688a7fec300418120871053885a24188e0e47067d827ec1b0e1efb0ff887e042ea2083117375b7f6f92a2b6b068a834cc1aa63c50a2fec300413ba087104ae85fc466ee0d87067d8259c182e171704eb83634135a0d833d7e87a842fa97afd87148ea84ad996afd8400820243d0209810f848213c2c9e168f04c7835b42f722726aa7ec200410120835235e87a0413020a510b2887c24109e164f06a782e2c2e1a7c7d04c787ee444760c09313e995f42fe20d870bc3833ec13f60c47060b85c5c13ae086706cb967342d11657d8600830242d660871053885a24188e0e47067d827ec1b0e1efb0ff887e0416e6083114e78243c3ec60913045d838cc1496095310b9589f6171e52e51c895f1f618020c090bc687ee4cd2a4bbd04fd87bec2f0e369b0ff885fc42d120c3106238291c3f020cfb0b7d829c42f4e1e97054b9e6f41c1e75ed1ad991fb2977b0c090f598391c178e092706cb82b5c2d1248cd04b29e6f41c1e2adb1eeb5e6f63ffe0ba30f88828943ec608bb052585bac1c363d5705828340c2ea6095306768c31a8d7b16b32f9e87cf4117a0a73057b82ffc1716170d0fdc972f6c4b217bb043d831ec14960b4b0fa58312c11560bcb0b358fb54c17950bdbd1e8cf9ac17b080105cc8286462055f3d860083024d87a3be104fd87bec130e17870f3382d9c3ece1ff10bf8934f4c279433d8fb18e0a4553d5d3d85a982c642e054d3d8600830241862369b0fc085a241b420c47055a833ec2e9a286ab09ed38f4f47a1f810bd88d8442d114e3dbd1e8300413ba1f8106d090f92f47b0c010bc082f047fc60ab50fea821c42ce2353719458db8ad87b0801060083024121a0a8d331687fc42fe21751059896974139a0871053885a24188e0e47067d827ec3f8e1efb0fc082104186216c106e0820c42f720b7334ee8377c1bfe166f04fb832fcbc820b81050c98474539e2756b4eec20042d660b8b346e9bd742fca0c15063b824fc107e089f048992b743ce6095304d18b3cc1c654add8404859ec16f60a4b06658272c2eb608bb0f558353411c63ed5044e879d45e1e0c88b46ec597cd65a5c590fe287fac3fb2094b0fe18ef52debb080125ae826a41b5217a9065b828bc803a1f45313052d76a6ba1f7724e854d76f2ba0ddd167d9d57416a67215048999572eabb1fff2aaed9a5419d9655d86db8a73c431d795d8b599f97412ee0db717ed888ec122640590f395f976100216b317418bf6c17021e73050c8254c124a5280ad2ec302413ba1eb33cb691fb4983a1fc51a8d92474f63a08310bdc91c7419f60887045385e9c3d2e0de5061287f242d127de105238391c3f8216fb04fd82a5c2e4e0c572e9682b7416e609f30b8e8c4442cd216e9043e87ff4d33a4d9d85c5859941bbe0dff0b37827dc197e3982b4ced3a741bbe0dff0b37827dc197e177f3df28920cee394e9dbe4e90a74b53a0e2f04af996342cbd5a9d8400952741b5216af0557831b44b65429da50e820faf93b0d7f186a9ab9415761753191a55276d13a087f0ba997934539e70d0b44ed9c7412a65f1d160b834cc14262cc91b8857c76dfca248319179dc76539e364110c759c7668f616b2a38eccbdc18117b1d8600830243d667e1d0fe485ec46e1e0de505f985e9c3f4e0cfb0b7d823ec1a0e0c870fc08cc6c1b821fd8a48ec30243f621f251c245847640ea31550b3d5f87618020c090b448311c148e0cfb0b7d8221c3d0e0d310bc082dc2943b08010ff283054187e0c6d0ba98e44c72aa0a2ca60ed50743f8a48ccaa0ec30242d120c470523833ec2df617a70f4b82a5cebda35b2a00ec200413520da90bd4828bc7e1608f933f6cff4c18d547ed8604957b4f4da48cd0b448311c148e0cfb0b7d85e9c3d2e0a9706f29d7b6ba5a24d2aaf6c302413ba1eb30fd196bb410521fc90be497bb4fc9a0add337687a5abddb09dd0f5987e8c1bca17a73376c25cc19f60dc717b556bb61802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b0bdd825ecdba608450bc28353c121e0d3305998304cbba5730baa858353c3f0a08450487837dc2ed225a90b785d42e1baa1f80aa85d642c2f0a090f0bb48fa2ab2170df7191582df416660a7b066587cac2de17e0bb2058353cf8160df70b78824ac2e561f2b052587d2c19960c3b0b35829ec46920cbca105c254c57157c0ba0b985a3c161a2c1716648c81c4a51640b8b599d7cc80e6168f05869cfcc197a0c3b051d838ec1496094b05a5822ec1236097b047187d8c1c465bf392208282c16160b04b9f9c31f451c217e305c98243c2ed216f933f685e62ebe70df70b78824ac2e560a4b0fa5830ec2cd60cbd0bcc831f42ed22461147057bce125216a90572895041bee4dd313358391c12561f2b04fd8292c199623cb061d829ec197a0c7d0bb482df4121e0b3306a782e4c51c158f38ffe96dcc125216a90572895049ba6266b0723824ac765609fb05258353c5dce0e1b325956dce13ba7fb33039827ec3df617870fb38315c106e087d34b98c59c1a9e6573870c82d4c2e0a2b1106995a5ceb8e67a7306a7939cc2d1e4173b4a987fc42fe21fd1269e539ce161a26b305cc8240c160677e2bd39d01cc2d1e6ab30525821ac11767c72b139c7fc43fa23f9abe39c2c34b5655c7386fb9e1cc2de2092b1d958292cd5660d4ebc39c5a3c2de23b2b06a78264ca0e76c130559581ce3d3a24e0a039da54cc4657fb385c5881d49ba60d4f0f3d821141296091b056d9a6cab76744d3356999f4ca3660b8b103a8353c3cf6097b04228252c1696091b056d838ec197a1ffd34d9dc6ccd1260b8eb8d9d0acc181151b3a699920ccb6661ffd305982c34f1660d4f355999ace1496086b045d96ace54860b98b559c30241c360cdb225982e3c856764b31773972ce13f60e4706cb89384489616dcb259c294c4fcd44b38faa914caf16716b310e789acc13660b991cc98a90ac167168f34a98fea44a162203042e82e3c1a9e0d5323e98c60418595b33865e830ec1496099b369985a3cd2a622032be98353ada670b0d29c1534cef2667a330b4782c3456cd4533b849828b2f26708450bc289e5c1a9e090f048982ccc2f761fbb05258252c18761feb0fad832f4743e0af8bd19d88cc1a9e57d30b868b3ec44763890b119c30244b463ec32cc987fc42fe209fb07238365c49c216dd0724820a42d114833842285e141a9e090f048988a2c16660b990bdd83864792157d386868b05acfa765d306fb51f4e2f56086b0bdd82ccc1a66091306818280c7e16509305745774e12a62440b6e9c3434472d4dd38b3297d4c40e955d396a4859eacba716f10495834ac1656172b05258252c16961f4b061d859ec3eb60abb0b35832f440ea0b9904818358c5a561f62b569c24a42d520df71335824ac1a56172b05258252c3e960c3b0fad859ac982544d3863e9254c171e5d93128582a549ea61665103a98a4cbea7167b16a4899aa9ea74c5306a79ae4c2de20df704229524c3eb6094b0635832ec2f32176904be8243c11c61f0d0b478968cd2a61ff10bf885f4459ed6953ae298300292a75d93054a83004d72616f106fb98a4c98a60d4f04229514ca9261f5b04a5831ac1976179904be8238c3e1a168f11019714e3f4208610fc05314e1426589305995514e108a54930fad8252c18d60cbb0bcc85da412fa090f04719be4c191a168eb7c9c968c7d861ff124c985f4413f63d9b062b9e84ad7270d2b0b958252c3e961f5b0b358f52412995d93849485aa41bee266b11e5834ac2efa0b7d31c85664e18ae08373d095264e1b2e24e10b6e85c7410ba0a4d0bad87d6c1496094b066d832ec1846082d06b187bd411c54a93862b9ca4e13f6529386ce89382c5270b8b103a8353c2cf60845052585d6ca9270a4d04a685c742fc632e0ac49c9c445ea96893856a8ef9ce1270a5312f35424e11763938b049c286417014093843585d6c17321799070c832f416fa177d062651c4e2d6616730fbb8213c61aa332d119854c4e100208090b5983914128a0bb70b5887bc41256172b052587d2c18960e1b061d859ac160a09050669828647e795e1396da89cf2dc2708010f68827c44796092b05b489e42f42709dd36098ad5c15661eb504da8360c17fa087cbe09c2e8c3fd23d56b609cfaf413b94c1391e582e641c320cbd05be85df412995813af208388c7b0d48138549821f2e02716d105c05404e11521ef0b009c2d0c17fd401385a1832faffc71eb31f67825cc13e675e2bbf1cdbec1a6957e386048f66c77c209fb0bc382f5c2fe24ee30f598a13cabc608710fd8825cc1be675e3bac8820caabc70c090f5985a24188e0a47067d85bec3d2e0a970b6e82ab41116175caf71d53f42e1a56e2a771c379474262df2ab71c3004181255a306a78377c17fe0dff0b37827dc197e1fbf28b19ca8cd2c6168906238391c128e0cfb04fd82fec1b0e1fc70bd387b9c17ce1e970f7d85b9c3fe217f1053887e042d820bc106e09358c12ca17b90f5987e8c50c609ef0fec82fcc3e462760a6b1c37943d661fa30ff985fcc3dba385d0b465a58e10e217f132c18361aa2c7177f2f31922542f723fb6af31c300418124ba32fd185a24188e0a4707238251c19f616fb04fd82fec1b0e17a7071387bec2f8e1ff10bf88379418621f810fe085ee447b6171f1d7485c541aaa0ba31b7d838d2bf47369b04fd82f1c124e1fe706cb82b5c77c21fb91b6d8c54297470c091d69830242d120c470523833ec2df61e97054b9d7b2ab470b8b2fc185e34e54651a307178297c9546095ea8d1c2004cd4609a906d482ebc10de08af0b57859b44b6566a3bd6196a8c2f7278a2ad51c5f7c2cda0c3ea551c59b4f58572a386048c95c8d860d870bc3833ec13f60c470ff38365c77c273230b445e28e18126f230b448311c1c8e0cfb04fd8361c3df646c325365bc8e3e92369b04fd87f9c1b2e3be1246682d1412ca53233991c25745db55323ab6193b0c5b664d22be91c238c3ec60e2314e75348e101216b32411859b419de0d7705c78348c11c608bb065d82aec1496) (ReplayFast.packedGroup 6 0xb6d0f3682ffc2cfe0b7f3d4d96f6c1ba6759105419b4ee17263bf2a69dc32f48c7608e30fb18248cf27708090b59832f41546090305cc821ac14d60a4b05a5859ec19361e730522839143cc9463b8400822ec15760a4b05a58312c14d60b990bcc824645a795c3b840082d0414820d74ba1dc288c1ad22010b21dc20041876093b05258332c10d6099b04659410ac0770d351edb8aef2ffb73fc1065e87d8c18323b56bbedc32ccafb747db055959f6e2d260ab2a3edc2774f7b71ed3240956f6e13ba0c57041b832cc15661ed3162050f6e15627012beedc22ec15760a4b05a5830ec14d66994b2edcccf43cd20c3b071d8292c16961f6b045d82dac6dd60ba30bb157b6eb0267d23276dc22ec15760a4b05a5830ecf5b70a6b29ad56b6e101208ab06d5832243e620bc8b16dc292c12d60858be6dc2b4417015cdb8ba185f7ad9b7083f266dc7b441a9974db84a6827c47b661f5aa26dd2ec451c178db852582d2c10d60d4b071d94d6aa1b70d310b4987a7411997f5ba52d85a22beb717d7051b833ec3ff608fb06238211c4b6d7b5bb78d832945b656b5b8b9382a9c3cf20df8a9adc2e64c6b7205b21adc20041732375530495b56e178a595aa6adc22acdd360a4b2cb55956e79ea0e46a2adc34cc9136755cacadc2774eb522cf70bf887a4c1b0e0b870423833ec2df61ffb05938329c146e1e7905599d6444b260df8a52dc32941bc9725b8400820243fca081504478268c3ec608bb0525822ac2cb60c890b2e87fd2b0b70a8d31195a16e7e1616b30435829ac14960b4b070d82aec7ee60d04a7cddee6c3fe1779b84f08348c50bd679b91f991c728f370e1905cc5ee6e64ee0c08adcdc30246d361fd10b445ce6e3f962483066582a8c3d761f62aecdc7c94923a0de50bf88a44410cd659bb039827ec2f0e6272accdc20041b520ba91cb95c66e13520da904cc5866e3ffe0e35069a8345415d96e9b845582aac14960b4b045d838ec44b57a9b86e98bb9ab5370801040485acc3d020981052885944c936090b05058382c867a2f56aa4dc22a411e1649b9219822ec14960e1b344dc24941609489b8489838cae13717870fb3905cac1370c5d056a824b2fe370a17058b99c6ade370c0907238365c559e1688b38dc2e342d99471b8b90838a2f6370c09156a9ac6e489624e0a58dc377418fa17b9250d8353c1716451b1bc0822ec1496167b05b9891028a370953049282c141c360a4b045d85eec11c6167d07195f86e2ed2401b070998f2c2df20a4b0ff5859ec129624410fdd90162943716b3061993bacefd6090f0bb498f2c14960e1b0b3d9006c4882601b0b7c87fac12960cbb0fb193fac7ff9601b8b3e88042803730410462832ec7fa65d6aa7f5db5ac2d6577eb84ee9bbacbdd641eb28f58294ce7d664eb0ff85cfae2d66596b05188292c131e0e1b0b3d82c14134a09250611879cc11c60d130f8e832ec625e16f2a8f5c302474ce6b6aa0f5cb3dcd21a4410af75d53ac13b96eebae75827729dd7098b05d28219440ea167b0f3d8292c129617eb048d82eecbad6090f2bb582c12b9d72d0104fd8391cc1d654eb8bf8993ae1b0e0847067d87fec3f2e0a37043e87a4ceb2160eb860487ec418e2168930468371416ca285cabb5c302414a60ad31d3382734d6d7417115ab8d0dc59ae09fb0ff88fb4c43a95d6ba4b5823e2dad709a50492879cc60820b13065d8ff4c15f1596b845d8de02d2d717b938b5525ae16fa0af8b8b5de9ac1bee4dd33b358212c4f2e0d4f06ee8ec9aecd7626b134b85a8c4eaa1f62bd35c7e2cc4d67b4b19b3995ccab560d4eb135c3774a0d5426b85d187c442e715c6b86fb85bc49ba6092b059585cac14960b4b0fa5830ec1576179b195f541ae80d6090d3d45501aef6964fab33d58ec9c1a9d4fab86fb85bc444a23780b3d5deeacab5547ab858a8b4a2f7573781065d82aec12960b4b0fad829ac1736179934c585df416fa094d04c7556aea5963367063e924acd256098f2e558de0411760cbb05258252c2cf61f5b054a82934129a171d0f8e85f8c488229cf1470827ec1b2e0add042e824944ded5cab8b598294cbe56168f0f8a902ac3ec608e318208282c2cfa1e7304a695b842cf540ab855d82d2c4ca55f2b86048d0dc56ae2cd70bf887fc413f62fdb061182a541c8e169706cb8238c6a6e0cbb04a587d6c149a171d0f8e82b7448820829060585d72d2577d8b2f15524ae1c36091b05258252c11761e7b25e5578aedf960c230471822ec19760abb05258252c1696096b047587fac14d63f0b28158294c160a1fe90612826941c1e398b1b758243c141e0b93043c8f9f45b65502b860083024686e2b57166b9fd2adf97168f36e59772c74ce090f31e58292c2cf623a925e5c7d8c608209a3122058f2e2fd608bb14ee85be2bb970a533ce55b72e19b60adb05258252c11761e7b14b35e72ee3961ed305c783554145971cb84ee87e8c10fa1f973ad4833ec171e0d870f4b8355c2fae0c2d0ff88330c10ba0ab30fa682b72a5971ffd06ee9832c14960e1b066d992cc5dce24b71d5b827ec2fe21ff107238d4dc171e0ad514335832e117634e70fb15fd2e13f617f10ff88391c3fa20c3133a5c5a242f621f80bda5c262c17160ba50432881d49ba60d4f0b3d879ec12f60d7b05258252c16961f4b043587dac2fd6099b0bad822ec12360bbb071d85dac94965a4b065e5392e17320b03069a85a3cd2a664b3166b5692e120a0d0305825292e1bba0c7d35c58263c152a0c2305268253416c6171d0bf182df43e260ba314708243c1c1e36eb04fd8283c160a08670b4b8365c138a0879056982b741bca250f04e6974b2d717698b3ec5823e4121e3a6721c5c294c16097d8b8b3485da41ad2090f0507828c4172609c50ff88c3d42ff1698b8bcc859a42efa176906b482cd4121e0a0f0b47828c4172609c534a9890d42ff17a8badd98263cb1e65ef33039827ec3df617870fb39222c1716207526e98353c12f6084505a5838ece7e60cbca445df82ce6160cbd061d838ec1496))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3f14399459ae62f17df2a13828d41a860b9b065f82d2c17da091d05e58f26c7c7945178691827843f2221a905ba5245e2e22179111969781ac22f08090b3d82dec14960ccb04e587aac9b4d5617966b8d0dc9f354617a77382b3c882e401326ce9de6ca2ce08ab0f558292c199617ab0435822ec2f760b7b3eb35105ea2ce08ab065587aac1496094b06658272c16361f1b0bad822ec3cb60b7b0fc88f97440ea1ee105b785accf34e536705f785e0c10f20b730f399fe641346170b062e821742ec61e65061f9ed6c3cea1ec504fd820dcb7b60ab3041f85f8c99b54ee7a8b3822ac19561eab05258252c199609cb0bd5821ac133608bb0bdd8796c16f61f911261881d413c21ee10bef82dbcface79a705f7821e49a4e695329b385e0c16e616b30f399fe6418ba085d061f9ed6ceb5209fb041b95f6c56ad53678b598238ce4b63bf8beb3c5acc80260cbf0bcc8238c3ec60ae90711879cc5ee60a0b0bbc838cae2cf2eb31df05459e10124da7040485acc13960dcb0be58292c12961f4b0b2d859ec18b60a9b103a9519c19121ee106ba87e24193a1e650f3985c2cff315467840485acc2e225e0704068388c1b920975057987992c0cf08090f4582e2c14ca1665103a859ec12f60b7b052582d2c199609cb0495821ac1a960e3b0f559049cb54e088f26d3c5e443f221ee111fa5969e2d5245a79101901caf34f1f1105d183032d34f08090fc282114113e0acf04f887bc411a22e88b753c227410914ea78400820242f221f91057087b844a455aa7a55385e3cc1794aa7b65387cdcc17952a785cc9789c2f3142a7860c82e8c45020cbcb653c2e642f326f273f939629c108a0d4f31ad5629e10024dd32f1385f3c3f0a1f4f2053c2da4c1257f27a79382144c1796f278b549dc9a9e4f57273b93d374cc1795727870e96c9cd64e0c4f305e56c9e3c9e60bcb593c20041012635b0628829442ca21e510ffb8323cf6954d27847d87bec2ff60cfb04fd87fec2fae165736098b35c156647db2a235049e2d1e17df29ad5789e10021ef104f88388412820b80b313c348c1ad22886bd13dc66c10015a278b599e71c13314a278fff838bc2f3e7cc70baf5089e100209a906d4859bc7e1617b913595509e10024fc70bf287f942f3e0b3504cd8292c2cf620750bdc85acc4aaa34871b7d53f1e100261c704d4836a41c5e43c6bde3ccc4412555bc78b3782e2c2f7226b306cc54f1e10d62c0b063550f1eab8e0a65103a859ec1496086b06cc5571e2d6617b906cc9e71e10d60a6b052582d2c2cf60abb3dfd5871e3ffe7cc70fc785d7cd58e0b15059a8266c1496167b103a85ee48f556ac7a96385ee4ba0e6f06a963c262c1b160a6521a35f31e2f720801040498d1c10a20c51052887c243e6e1ff705878323c2f1e0c4f0f2782404b8d617710b549ed1c3d160b8b06a782114830d7b47a3d59741c1a6a0b5519b35cd1e10ca3c35103a58d1ebc8e4946a1a3c20042d661e732383859ec12f60a4b05a58266c1c760b352bc3834d2928f643b065e8bbec3f360ccb0f3591e6abc8f0b15059a8266c3f360a4b06658312c3cd6435aad23c7e4473ba1790a523c7ee4b8d5724786119520aa48f1ef104f882004101208d105688e7c2988f1e9d0b4987b32a88f0c09072382f1c124e08670b4b82b5cf6b67f870b448329455b57f87860482a242f8a4942a7c3c7f9c2d1a6072abc3c5c54197a0cd505c05ee1e10021fb923839b61cba0e4687059a834d42e2a0a2105c05b61e2cca20750b3d82dec14960ccb04e58266c3d561f91069a87b8415c23b60a0c3c200410120c510528859443ca27c8706fb59a1e18461f7ca343d221c7daa08ab05558292c1696099b045d838ec657d7c87bc438353c123a626b3da5945ec7f0e0e23205d5e21e1716737b3abd8b05a910f40070bc85c21ebc8208231ec35821e10020b351d03834d2be0f737b2d835bc1e10020b35069a82c542e2a7106a383cf61c1c464b06ad83dd5ecc8760cbca583c5acc1a962e83124382d2c154620c6ae83c5acc13360b9b1b7d8292c16960c3b0b3d82aecd20f08e306119201ae20f17553f035441e141a165d0f395041ec11a5ee2bf03c2d546d015e078b598596c2cf61e730b2e8268c141946078400820241502168104b0835842ec208890bdc90feaf80f608d2ad15701e1c36091b05258252c11760a3b0f3d8b16af00f0b4b055d9f48ad00f16b32403c32f415463bf8a803c388ce7361e72a003c272c17961fcb192e8292c16960ccb061d8ab728ff773fb045b5efee11c634870fb15afeeb7361ff0a5fdc2114c46573fbb046953f2a7f70a4b0b3d881d287f77efb103a859ec3cf6097b05258252c1696086b042d8796c1c760b990bcc907ec8cf60cbca0fdc25f48ef57efbb07d96bec10d60a6b052582d2c18760abb181d832f2b5f70b99070c8cd9a95f72c1704818340c79e562fb84e582f2c3f960a4b05a58332c18760a6b0f5d8f70a89f7086b05358292c16960c3b055d9fcec197960fbbdbd8238c19760abb04a582d2c18b60a6b0bcc91dee2efa0b74bdbdc25f42f326b7b84358b0ec14d5737baebd8238c4a520abb0bbe8f6a2baf71e7d04be8b2241669757ba2bd8380c120631e0a2bdc7d8c6df60abb069a82d2c16062510a8bdc238c4aaa08bb055d8292c16960c3b0535832f416060b98a33dc2c0c12060c0cad3dc5acccd764ebb057185b8c3dc609e30539926ecb3760b990bcc825a41002080906918238c11760cbb055d8292c12960b4b0625822ac12d60cdb0615823ac16560b9b0f6d821ec67220b81312c821641c420d210496834d4c3362331047882db41ba20989066282b62b3770a6b05a58d8d293771e690ba285e64cfda0cf8a0ddc200417321799050c8b4f29d772e353b5dc22ec8c763c90b35dc2004101216b30528859443e12164f345d830ec14760e3b05258252c169608bb048d825ec11c61f63049196fcad1770cbd3f9d82aec16960a6b23cd502eeb5362440bf9dc5acc11c61f6304918240c15463f2cb39dc27743eda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x742fb9bd832f42d460b5519085e0be11661719369d5a0be1732217d13e45c0be3fa21748a817c5cac3cd652a6a017d273c40ea167b04bd8292c1696099b06a5838ec161a0d3530438a41a979f0c0104ee82b04b52a1654a1e7cae847a2228e0aee7c200410120c510528859443ca20c4f0f279673e12027a8ab4e7d323c829d49cf858697c1ae39f0801061d824ec14960ccb04358232c5b214ecf86a7824741bed56cf840085eec18f642cf052587d2c17020c3b0b3585e6c9f1d42cf8bdd831ec14961f4b061d859ac8c9e0cbcb267d633c11963a09119e5633e189608cb05258332c117617bb049d834cc16663b0b0b3e8adc2ee9f08093d1388f2c10d6166b06688292c3e96293cb9a7d181c161a1e76b1a7c23ac7c661798bea7c2004ab1e594f05c082ac411aa0a2d066d9f93c15b5594f8b6882254129a74db10e485d6ac29f0a7b1fc85053e3e1a7cc6bf27c292c1296092b06559e83aec9f5a4f24c79e93c2d7d464f848c82e62f49f7c8f043f5693e1a1a47073e91822ec15760a4b05a59f13e11560b2b05359183a989f0d0d3e915d13e3f921688aa27c5b445052504f05998284c10260cbd13d58bb22a09f0c3b071d8292c1696092b055589b229f1f08011baa85e6417320cbd05a082c0c12696b8f856882da44795738f8f869509aa71f166b29ad58e3e10020809071085cc417320c891e4e821aaab1f0c4b06a58292c1696092b05559e83a931f080104048599440ea167b04bd82dec14960b4b0665824ac1a961eab04f898a3c3de16a8f860482fb45895728f8fc08ac04140d628f8b688334473e17c8f8586835547d0e0d34a647c2c348c0d748f8b599dc3cce6e0b3315058304c3ce62aab04bd82dec14960b4b0665824ac1a961eab29235dc3e2f760a7b15398292c19960d29062587cac44d5730f84048304c118a0e230b798327448ed6d0f8f8685a3a9a1f3f0b070c832f418464898a287c312c11960a4b0665821ac1276179905cc9043e2ed2205abf07c5d143cd21ef8b707c30ec14d638bcbb07c22ac3f96660f9f6a93a9a8c1f233129535e83e46625e12ad07c30243d660e4706cb895041a3a0b1d066e5f03e2d6617bb043d9303e14960b4b061d859ec157669070fb15603e2fe20d870bc3833ec13f60c473d8d5003e9eb20cbd0462830ec47a63caabbfbc5e143e3e091325fb82d4cb7ef0e191c7e8341297ef45f72afb821ac18d60a4b04a5830ec3fd60cbd0bb4833e2abef0b99050c9c5c28bef0c4b04658292c1996086b045d824ec6f061798a0fbc7c6c19360a4b05a58312c16560a6b295359bdea17a0c00a37bcfb54f76d7af78f9594a9ab5ef2e91103095adc452572f7845582aac3d560a4b05a58332c11760e3b05bd8b16aa9ef0c3b0b3d8d16a89ef0b8b287b5e3de1002230105cc923de14820c2105c0543de81ee3ed538bb503de11560aab0f558292c16960ccb0435822ec1c760b7b35bb56dde3d862e02b5bbc81d43ec608e31ce18fd0ac6ef0aab22bb88182faef08bb0f5d8292c199608ab0fe58fb54866d457796a88b9aaf2ef171106888ca82d2ef507706c59c5de100228230fc885e44ff6e17110688922dc667a62770b518d16c197a3243055d82e0416960a6b1baa589de10021f63124382aec17020b4b05208b6a2a8ef08090b5987d8c11c60d590bac82d6461e61e64a83bca08cff6e75b6a03bc21148b4d7fb78b3d825ec14960b4b04358352c1c76333d305e5eedec5f61f910bc898edc667a743b269d58ede1c76093b05a58332c155608cb2f5b5d6de40ea52b6aadbc3864648565b7840082e6418427170acdbc59ec12f60a4b05a5821ac1a960e3b199e9a652bd6f0801040485b8419c22522ab5bc20247c820911245b8ccf4657a3ae91b2083222a56f0801040498bec3f2217910b8883444916e333d2f2082e046c820a411fa183222916f08010404838ec12760b4b066582aac11960c891b2082e02ae6f0ce111a159cde18760e3b049d8292c16960ccb049582aac11965246a19bc7e442f2216e1067088c8a9a6f7a3704005d4deca6e553785a1859baca6f4013199e514de3ece5992bc9bc30247d865cb32cc9524de151a4a9329499095c13f61f6729eb578de13ba1f972409538de3da208f0bb1bc302412ba16890b49881aaf46f17e50ff282054182a0b010440838f4b2ad4237862a82332f86f0ad10478570de13f60e072b2b530de101216b3248b99f5ce4b609a30fb1822ec2d761ebb052587d2c1996165b054d87f2c3fea1f910b858e90acfaf16b30f39859ec149609cb10b087e42e7af178527cd54f5e180209dd04da87ad4172a17953a85821f2ebaf4097228b833941aca176505b79459cfaae6797308b822ac1956178305f78292c129609cb0435822ec3cb61f910bc887d84142240130600827742d661fa30fc282dcc3ce67f9906058268c10ba17630b6e87f0c3d2e099706cb833ec2df609fb05138235c2d8e08270fb387f642cd21e990bf487ae42f460abd0f4182fa419821eb4beabd459cc22e08ab05258272c11761f910f7094d9af2af16b104765655ef4ae6957a04b8fb5411560cab05258252c10b61e5b3a4b82dbc10f25996ab2bc30042cc2178105305e95eb72e7c56ad2bc22ac6be60a4b13795c95e3f2217913a2b8238a84af72930f7d5f15e812e1665362bc7ca4d32e3ed4ba2bc20242d661711314b832242d8a177304918262417321e650bcc8201415f20ae8b7cbc5a4c8fb6083f0536830facf2f79a70f88891cc2cb55b97a04b822a47daa0acf0455832ac1496094b042d8796ce92e0b6f2e6d9a54c80264d272ccbde69c17dd6997845587aac14960ccb045d82deca6cd7e97865f8350cdd2f73fb3e0353a5e18121fff042e8797415ba1f491eaa56a5e1a864cc2b54bc3344113a0a4cb94bc5d0c725224c2b14bc5acc2e8624c304cd8feac6df54c9785bd879cae92f0d2304f082dd2c92f0c090f4487b842d120d75065285c74a2855097871187c7412e94097b08b881d48c2e1fad398b820d4143a0ded18b5832fc8026) (ReplayFast.packedGroup 6 0x69530ff8610061002080906258392c1a960a4b04a582d2c139617ab043585eec12360aab0bcc82e6412663ed505ff93dfc3f22179105208308415d25737066487b2416094bff8400820249dfe0c4b06a58292c169609cb043585fac2f760aab05cc824cc7daa0bff27bf87e442f220c21377f82be413125c30b77fc7d14b8614effb3bf82ffc9efe6aff0b32903faf5ff086b2d37829aad5ff40ff0fd28fb543e5208ab05258272c1056086b0bf585d6c1176179932db82be411c60b6906c8827443cea16750626503fea9be0bcb2fbfc2d2c14d655f6a7bfc2434191a45a705df59dfe126617bb043d831ec14960b4b0fa5822ac1796166b1f6a996dc2e1a1790a6bfc21142f0a0bff06cf824cc2f760c7b052587d2c1896166b2afb585fe100216b33b5f941fc15c616e305398593c179e1fb9045496c7c12660bff0fc28367cd71e747f2afb82e042cd635b523775d1fe18960d4b13be8292c16961f31049582aacb85e3140a83fc5ee41a1a16b33bdf87b0c1386084f3f9f5defe100208090b59996fc1c8a094506878233c11524b5f28af87e143e3e450f35c782e0419620a191cb1596fee37e59bea2dfd24dc151a49beacdfd03dc7daa6976a4dfd2a4cd82571bf84008202418a20a510b28824049ba64fab11cb5dafe9cbe090d355f59afe1202696aa35fc37bc54ba1f11059c5aafe2f7208010404912fc18a20a510f848213c2c9e0df726e985bc4f00e0b2aa25fc5acca17e673f05399ec7c179d70bfa9378b8d2a17f16b30f618270cfe7f0dcf05b1822a411760a4b06259637ace7f613f0fcf85b3c1152455eb59fc312c11960a4b06658266c1176093b195f574fe2d664707389f8292c139608bb27538238c3d564d5b07118f9c2e27f08ab0b3d9e5bac27f6e3f069785d3c115240deb71fdd0fc119e723f3d1f859948c7f72f71f6a5e8fe2d6661172a6f881d4d2dd723f86258352c11962487052582d2c199608bb18c35d0fe11524b5f35af960fccabe455eac1fc20242d6640df0722825141a8a090933ef837bc54ba1f110bc88b574167167df86049f37c1896174b04658292c3e960ccb04e5820ac12560b5b049d87e442f221ef104f887d8413c20ae1050882cc42ea20d6f043c94a7c13f60e470ba38331c10ce531322878257c131a1f1f06e8906bc138a4093065285c7476517cdfaa6f82f2c16960b2b326f5d37e48460d6eaa6fd691c100164df8f78827c4f23e785eac6fc2aec3d760b4b066582cac3f96755ea06fc202492de0a4b0455859ec40ea5b5f0f5d897a419965834adafd53dc3ec56b5fa8af9157a96bf1f1b064d82a6c14960b4b0fa58312c165617cb3aafc7bc4f0be09f0b2afd289c14bd455fa4b78292c189608ab0b3d881d4f2dd515f840485acc1c8a2962bf2fc20048a1e392314615397ed8de465f304f5597e18ae083728395197e101216b3052283914128a0d45068787e7c3ebe0adf046787ee41152705f06ef82e2c83ee1e64bc2fc20043f221791062088b12e0bf4d9f39c78297ac0bf08b3177385f8c3ffa0cbd0bbe87c542f32165f063582e4c12961f1f0ff5833e2e73f099b0bcd87e6c14961f4b06658312ca05d4d9f8b8694a7c13f60e4706cb89384e2ce6a8f0b8e8257cdd3e0c3b1dc18292c15623472b74fdaa7c1bde087906b78afd46aba177d3b5d9989ad53f65af05d190a9cd05d529f862b820dc56ae6c1305598294c13ba53133e578257c19625bdb0f698597c10fa6e1306c987c7ac13f571f06478213c2c9e1fb92ee753c7e191a4a46bb8fd73bc15e1571fac8f82f3c3f727b1f84549747ab63f17bb063d829ec14961f4b06658312c2cd67af6ae8fc223492de0a4b0625822ac8cde4ea73c8fceef4a54d591f8b599787c3d8609c306e787ee4f25e170d05b15787e3f72661eb70fc2234e48e5a57192e9983acc3f0d0d1411903dc8e0e660eb50fc20241912170d1b205487e1002080905c58f954b9de748f04f887bc412820c410fa899bbc149608ab04b5830ec191208590664826441b960bcb0be587f2c12960b4b0fa58332c11d6171b06dd821ec15361ebb0599834cc6e563b0b0f628d92c6a9155ef8400830ec1c76093b28278292c16960ccb04e5824ac155608cb0f7882e041012173129b783222cddf170d24b751bbe1002080904f887bc410420e2131c782e6413124b6f0535573be12561f2b1d958292c19960a7b0599894ac571558efa87787cac76560ccb30a7543be101209f10f78833442e620c8904558292c2f763e290699832f414063530b5b7c5c34e2ed4b6f85a582f2c1321536f84008202413121f51116282642dadf092b0b958292c3e960c4b0b359a652f2df16b327539a5bea00e325ca4b7c2004101209cb049587e442f2209f10f78826241882082106648ca828cdf092b0595969be14960b4b2537c22ac17964ea6a937c22ec3d760a4b066587f2c866d6c6f8ffb834bc3f5e0a6f0ba787ee41152686eac37c223489ed686f844691c1c81ee28232753581be149608bb26275febe1c4608c516fb5bebe989e0d0d15b5822ec1a660b3305259c8bab75f0b990bcc828641c326ce0a9d7c30ec1c760a4b05a5824ac10d60aab23075d6be3df609fb38b3596be11760abb052582d2c18966e0ea4d7d81cc13f61efb384d586be3cba0e0ca0d7c30241bca08250b44825741c5176af84ee8374cf53608b306598320cfb620bad0b3c82e4c1b1962af865087e02855f0a2534575f2be3de27bc705825b2be1ba6782f3d4d5d2be123a081d05f682f3c16fe7d4f0b3f5a2be3fd227fca457c271494860de51f0782294c45e6d5b06c39ff8c19f609d6ab97c5e1c3fe217f10ba882cc4160a0c2504d282be41b3e09c533cd5f4be2d66462f0f618270c3eee084f0bdc944ba8a5f522f0bcc5e4be11760abb052582d2c18967c4ea897c2004161a0b63045d82aec14960b4b0625829ac17365042a317c7ffcd39e17770fc785d7c985d722f85a99082aa45f40a705cc588be181217f130469d13ab85f08d104f85b0be108a0bf0a617c5ee4805d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84f186a822ec15760a4b05a5822ac14d6e260f930cfb54173217990b86ad803c4c30d0d376868986100208090b59bda84121ad5a10628829442ca21e510f848593c12020a0926279f03ccd2a08bb065d82aec1496094b05a5825ac19b60c3b0b3d82cec2ef60b2b0535a6e84131e176d06fb87e2d4f424b1b065e902ec13660e23040987c741c6616f30681881241331a7a18bc28243c9a1e7faf244d85da49eb19ba18bc682e642f32549b06fb87e2c3ffe17710676bd684e7f64b1b065e9ff6c576e609b042c8383c409208792fc68283beb43178520878243bab4316b354d0829ccc4b217bb043d8292c16960c4b045582f2d5041a9a1ef50913dd33026b2d06f7af30410f208a9046787e2cdd2e178556c087c7bbd430c4b04658292c199608bb049d895abed43b8a10bb8b6c842f0abaa10686bea8415be9d80fd50d72f489edbaa184008202418a20a510b2887c242c9e090f4e5094b94131e09cd048985c344476455b05a99f86c801d9ca18bc682234f81e84a105c785d4c1c660c133037b92861c36167b344d8910309431fff04e695573714308010404b028418a20a510f848593c1bee08a96850c23c412560b2b06868b0eb8143c7210467822a4a2be1f1b064d82a6c1a1acf21852582d2c3e960c4b053585f2dce430b995b0085e638e43e921312c82f3c11529920ed90ea4859242ad2106238291c19f616fb06c385d9c3d0e0d670ff885fc43f1649af337ba94842cbe0c6d04af6b48618121f8b24d7a94842cbe0c6d04af8d19cb01da521ac37b1486c4b217bb0525822ac7daa99218b86b6c03d243170d227b6a4863f16c280e490c3025dc4281210bc38a90413f61f8b24d79ac6ca5c981218ff885fc46a6e52e50fc5926bbdc430c470523833ec2df60d870bb387a1c1ace1ff10bf887e2c935e66f729726e8863f16f220ed10e28841bed9a2184009513c170255ef2c77628861152771ef910d85fc2ee2cf010686af08558421ff7069787ebdd841bc21864787e7c167eec218fdcb1d03584316b35320b20843d8609c30b398213c3f720b636210c22ec3d760a4b06658312c11561fcb5410cfb54a9bdc8218bdc9ce3df28208090b59a2a04148a0e4506a28297c151ae5c105c5859941bbe084563e0a9f0410720ba3341791afc5b6242a6d3e0f6f041bddc7c1861d8ee0c14960d111c3976f079782355d3313835a4ed75cbc186b7821e49a4e69533046b570418960a4b04e5821ac3f220b99057083864fcbe0cbd0f8f831f59a82655b39eb75706a9bef1c105e57970656d65f8d06b7a66041bde087958e08292c1896a9c1861d895ac1576f1c185a59eb6b638309cb04358216c11760b990bcc87d8c11c616690b5187f0c8bee0a19040082e04d9c20841057087c7c1b22178504e2837d4b876171d79609041c1bbe6953059985f8c4b99f2c1a6939a54cc11a351b66a087f648e3a0c11067d8241b7983f4c105258272c1176179112b5834447705f4c18625830eca9be272912b579307be82fa41231fa130610021791068885c44916e80c10525822ec3ec6345b0b5182dec197a0ccb384387aad4e8180c184008312c1156a740efa0c20041b161665103a979042cf60b7b05258332c13961eab518069d06d43e0b80e3a0d1c1de6821665103a859ec16f60a4b06658272c3d564ea6f9a0c5accba7e3ed5045587aac9ab60a4b0665822ec16f63b1aeea0c3864120a0d05066982ec39a830c0906c385e1c19f609fb06238219c915e1688e2a0c2e8c1a718541869183363f283080104048314414a216510f2887c2412023e8730339701c989e08bb055d8292c16960c3b0535ab904108a6faf06a76b9072502626b065e9392c17324afb06a7659061bde3889235f699062f728f814fc0aa903f48309cb0fe58292c19961ebb2daf6a9061012f2410f849773be4839c4104c58362c171616657e208377c80ee655efe20c5acc50467fb70f39671070082f44122d3943dd6d020a5efa20ee10489eed2812d7bafe0413de171f34a9821e4eb5db84186efa410414be69530f7d9acb413f6998138b3b410610f20deec820d90ecd67e737b2b67a8e03008308450bc2a0e037f035f07227b87efb3f0316b30f618270c2ce68680c7c0c5acdeb0208450bc2aee043d8609c30b398213df70371d105b16ee0757020b8b06ef8353d4101ab8184008202507020c510528859443ca21f092ce768e06197a2bb7069960e07bb020ddf3dc3a2a03bb0344f74ec0c7c7c8a1ead81aafb821ac46d60a6afac0f5a041a1e1f5f32af92fece7f60ddf3596821e417160def4cc0d96bc11c61f6306118ff04187671cf052582b841396086b06c8828e41731fe818400b780417020a6b0f3582d2c19960bcb0fcd8d44b6d03643b3a1775a062d66a281654087b0c138686818427bea0616c608bb0f5d8292c19960c4b3b0772a0725028a81b033974fd650340f71f6a74a0681ee46f6c940c200591020808d140fb2053101c2818604823ec67c63fa9067d820a4d109ec818b5987b0c1386084f05b1822ec15761ebb052582d2c199608ab05cd87f2c488e0b34cc40c200410124c2f6440c314414a216510f2899afba1030b8b1add64206191e69530b476820640ea59b705cf602063f6208a50f426fc061022ef00ef80c59ecf1b6097af780c2e742f8a1748e780c5acc15c616e30f718278c14e6164f0537822fc2fba0db30fdcacc03b60317bb043d8292c16960c4b253762c0617460d25059c6cc069afebd00e980c200417960aab5180c5e441a220b81164e9a87b7a034bff06cfa10042e1a08010fffbf8042cca3ed50f94822ac149609cb0bd5821ac10b6175b05ed822ec2f3208e30fb18348c15d2094105a082904129a0d91054e837d45f2dfe01f3009ebfdbc0308010bcc82e656c020bcb05a582e6cc075b601840087e4491ee1790f300c2efcf5fe08010bcc82e642cd2609304008250416820a4104b487e443dde0dcb05e58271412960b4b0fad821ec129a09330b3f82ffc17260a310bfc8229c194e0cfb0b7d823ec170e) (ReplayFast.packedGroup 6 0x1fab0ff582f2c19360abb0f358fb54e4ad99318b369a73bd2630b8f0b368353b92634ec305ff624c6ad860dfef898c377c2cda095ee898c7ddc15ee4606f098d08dc51c1a131840085f943fca179f049f98a5c2fbd9e31845d87aedf9220a4b066582e642f320c4b045587f2df0a1a63185c5add438c630a5f7260618c67aaa0adcfd18c30243d3a34d304ae85a24104a702ee518c2dcc8176451b12206c8c7be022074e918c5acc1b4a09255118dcc3c3ce5c2318fb69f4bb04630e475c187f0c613ba1fa3050b8225c16ae08370659833f419860c833eb082eb3286308b30beb820dc19f609fb0623ae0c61b2e6a8eec18c2c342f725edaf418c3024106e0a371ecd827ec3ff60d9704238e86bc0630c010604823ec188e674affe8c20041012ded10628829442ca21f0904278593c12020a090b47b9f46191afbd106fb87e2d37a1fbd1aa4daef4612562c3b059566f462ee2a3d1042285e141a9e090f59e8df86cb80ece9115db89f9b47a34b1b66e88aedc2d460b550fb1822ec14961f3b1333737462d660cbd7e48830ec1c761799052582d2c2f5617eb045d825ec11c640bb0bb9833cc12463cab05747c74612060b990435829ac14960b4b061d859ec15766807047177b46101216b34fc8b4d44148a0e4504a2835143ebe0adf0584821cc14be08cf0fc5add44191aaad15c28b534355a3410706ef946642cda095f192b91b0c2f0e09fb0ff38365cc0e61fa34b2085a3410f2169d06b782b74e876085d2d3d753461866a9c105258272c10d6099b0b6d822ec1732179929ad8238c3ec60903051d8252c1c56091b05ddb7d4415a6619b0baa82ec41609df518400835541c6a0b4105c0830842cea0d90dba8c21142f0a0ddf73a8c7c7c8a1e5baf3eed821ac14960e1b064687d8de6a2fc91070992fdbe6a32bb7048183413a6a316b3662882b8c2dc60a3d05df82f3c3f160b0d0400be544108a178505ff8367c1c6617bb063d8292c3e960c4b0b35914bbf2a3f2510400be9458ca20b4b053582e6c1c760b990bccbb945fca20b7f06aa838d416826092ff28e794410f241bb0f7767946c11ad650f728c20041a3e33911e5087c4414820d90eb28d06ec14321eef4c28935c38ca30aab1f6ab4c03f4a3080906258352c14960b4b04e582aac7daa4da6f928c2ffc1c6617bb043d831ec14960b4b0fa58312c11560bcb0b35bb1461732f8510bcc7314710a2a85105ee830f461aafc91045d8292c11560b0d37687e1467daab600dc28c312ccd6645f6cc28c2714bb36595ad428c2c34bdb5c851a76d9313b10a30dbf7fc87c14618120e4705e38249c10ce0d97056b9cd342d11ff918b86be905650284c0cfc8e32455f21ef91868697b6b5f2308090b59b6e44148a0e4573c88297b2f231f25365779e46191a08a90f3287c6df7230c9b679082a6bb7230d0d4ac8836fdc72245f7674890d6c14d60b4b055d9313bc7230ddd7ec887d8c490e4edafec8c240c1732086b05358292c169608ab061d82aec46623bd33c9d65646100216b37f4887b0c1b860bdd061e8c355f92208bb065d85e6417320a4b04a58312c18b60a1905c085c5414820b74ff48dadec2f320b995348917dded22ce91865ea3a46c0de0c3afb48c200412fa177d0fb48aef4e52da69184008240c1606091912438dbec1c6a0b4105c06aa461896248719218292c12062154e948c312c1496086b045d82e6461aa55b6fe48c21ac14d60a4b05a5830ec157630d5065e632462d6616e304f1829cc2fba0bbf0fb682db417fe167f0425832341152e1114f88b22463f0a0d9f684897dfda601d09186258392c1496094b04e58246c3f22ec110f70970c33e2370bf0f77821e43ff2cb1106258392c1496094b04e585eac10d6091b0fc885e65d8221ee10570970c415d1cb118400b4c0416960b2b053582e6c2f3260bd2afb859a413960dcb0fe58e48c1b3e0a4b04a58332c1682094105c982714d6b608ab062d87aec1c6a08f104fd87d8c13ea1f31072382f1c124e0d97056b9925c6281e111868f8f2846a81c111840082025182209fb0b9382a9c106e5bdb6608a48443cf20d9f050cbf04417020e4b06a58252c1696091b055588cc514221f71046890c23142308f1057c87cc43e8a3140c908c2774172609c56108ca3842dfa6b5afe08c59a416d20d9f05c98d1dbd8230a19065885c1398231f25339d630461c8e0d373b1b9ed6ba82316b3041aad9852dc20ae30b7187b8c13c60a730b2785f7417fe084b22df834342f72080962108238c3ec60d2305d187bbc1a3e087942f0822a5cfc20c4b06a58292c169609cb05559369bcfc308010fff9537c8cde7aff04e58372c17960b990bcc8292c12960b4b045587eac3eb61edb4af0823b51bc20b8105a08250411e20d4d0f988227462818de18400828041c424e37057465786100239230b588250411e185e185e782114c11ac9e10b6d8292c189689e0e4f0c7ffdf1c189e18fff822ac1c36a82106e582f2c12960b4b0ff587b6cae5e16ed04fd82734a88daee1845d87aec14960ccb045587f2c908996e18b59a4b843d8609c30b398213c1a1a0963045d82aec14960b4b0455829ac2f726ed0e970d029c133d92e1840485acc3ffef0e10522835141a1e0ddf0425916fc1a1a17b94b3097e34119e0d6f0422a66041bde08796470be3863dda16ed0bc682734a88e09fb5cb0723862db6236b0f6d7c3863f72c56142b0916fdc1c3af61045483434504684c104008202418a20a5168506bd86100208090fffa5584121ac7410628829442ca20a0906fb9313ccd2a0845045d832ec3dda16ed258d8292c1296178d04e6830ec3e76167b0bbdae584197a40bb04fd82b542d467faf07238243cac2e0a5313336558697f60d0d06fb966fb8ac3084b42b0c353df2c3088d63a06e586180209dd0f7d85e1c3cce0b670fb38315cacbe2b570ff885fc4d8269e610fc0836842d6a0bfd0f2a67986180209dd0bc082f042d6a0d830fea6d986186617b95330659861152bcc0f330c7c458a81a6618b59a89842ce6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ea6dda4c5bac3dd69b4985258252c13960e4b2a6f62d2616865d3ef9a4c22342f720c0952a485ffc109608b30beb820dc146e0cfb04fd87fec188e086706cb8211c2fe22037701882a24781da54985a1b1d038a93fb890bdf61526101208ab04b585bac19121f9945806a52618760e3b052582d2c3ed60b6b042ca1503c29308356dc468527c982c149e5988ccf30293fa497f24c5d0d7c93b889045d82aec3d760a4b05a58332c189608ab053587f2dd8a1e64986ff9426417160d4333d07e9262d6687890b718278c11fee289592482ffcd33284b0d924c27743f46084b0ba1b3c04b5e275a96944abe24b01e17f106c382e1c2f0e0847067d85bec13f61ffb06238231c12ce0c170b8b824dc3fce0a3706c685a354092082505ce92ec410fa08837024c320c1759a049860485a2466ee095d06528b24c3da617d504d66be261662d35105d285994160a091b068d8252c16960e4b698061e275662e4c0fdc4c338c3dfeac88edc4fce2419c61e4f0f9f87bfc5eba0b1ef9c4c2005bb1217e50ff2824fc2e7e0bef0ba18930c174636faeec4f1625cb12a5890bc78213c2c9e0d4f71448350c4c26ba20f2c4c212d3311a5898fc5a3a238b131fff067f82bfc3f1e2f5d070f66626100208090fffa3a2418a20a510b28879442f1e1f8f04278593c12020a09070785d0cd2d62e911aa08599547a18e89ed44b5a241a3eac88eb44c5d0c3ffe8a8918c882bfd9e02e1110b32bff43b51316b3069e87b0c138638dd048f62a263efe08ff18c88287ba51375a92fad9df6bc513178d4144b0a262e86d130c144e3224188a0b0f04978337c3dbeac898ba1b93039913b231642863227e1629d090fc5b9223a9135d6b0449929d3c9139b09604482115b112659afc44c312d8ca1b889adbb85acbb1130bb55fd887e8c2fe21ff10fe8830c4fae2e030e844c211c3ff60a3733ed682261876538ee044fbc24109e0dff05c58350dbda2ba20f784c5d0d7442bb096384bff4413160d8b05c5859941a9efc40e384c593c17fe0b8b6f686ec261bbe0b8b7fe866c26100209a906d4838bc175e086f0b5985d0c1b32086b05358292c1696167b055d881d4f7f59d09e3388273589e2174305da85acd581217856b04a24241a7a1673042782f74187a0dff04cf82e2da522fc912afb624262d66bff10400820253c120c510528859443e120d4f048782e2d67a19e09e6f8820242d660a450722825154c620ddeeb04c200413520da90bd485fdc1c5e0baf043787c04127ade713d13828bc9b3a086b0635829ac1496094b05a5822ac2cf61feb0bbd8326c7ba6d2311b996b026100216b34cf8a6024135217f7071782ebc10de1f01049eb79c446024d9d3ce3660262d668009069e87b0c13861673042782f74187a0dff05b182e2d3c6180098b59bdfc57fe30a730b2782ffc1716aff1b12c85eed99e2db00fbf8c20041012a3f10628859443e12090106a782e2cf81eebf15af88243bd7e37e1b66e88aedde3a20e330fb18304c117634f1205d68fc6101216b366f8829141c8a094506ef82e2d6be2e750e6f8d1c1dd1620b8b64286d7c6146209c56fd8b97c61802178705f887c842ce2bcb106608d80333e36b2d6178a6bc42d66def1057185b8c2c9e0bff0f7782e2ce17e0e3306d287e946a3ddef18400ba2c41716c74104808283ce8763a0d0691913ed9ba21fa5047182e64bf1a08bb060c98b6b35e3080104d482ea42fee086f0f80824f43f9e4d9d1ede87e947ce5c2f18b5985cf43d8609c30b398213c2dde7d7705b1733c6149608ab1f6a7d3c62d660ae30b598278c1b3e49bb0f77713c61096084551b885a7581e290f104fd8391c2e8e0d3741189d8dc19eafa30c878c2c5c106e91712ded703c615ba1e9704cb8365c19f616fb04fd8311c118e0d17049b820dcb7b643cf06008302413ba169319938a3841166e13110358259415fa1f2d0b44838a4988e17210618af2c346e30c01060482775f36209fb0f7d82c5c106e5bdb48b887a742d260add147087a5c132e0afd067d85bec988e0c470463824dc3fa20c311a9b92ec42d12bcb104b291c6b22e309dd0f4e85a4c51c208b3057e82cb41199de71840087ffc13520da905d7821bc2e860d9939c7859ac15da1f4b04ed719c7e4e20baf043785abd54e2084b0422b71c354e3166f06a1859b4e71df271e938821150e61d271e138af1c41bbef1314258709c758e2d4714e38af1c61096dc7185dab11c338e30bff6498a12c358e316b30f618270c109e17437d40751c7c8e2084b5b98791c6176af8b16238f8ec590e29870fc38c30241c8e0d974318661c618028ab106f8aa6c390e30c014038837c43e42bcb105608d34c13f60b172623601c73f626c2f5fd8c5e1dbf6309fb7cd867ec618021fa30618828c5796208a10b90b6ec42d4a0e290463833ec17ce1e970b4685b73b76334d304fd85c9c134e0bd7041b859e5010216933ac88ac6bc7630c010604ae6c4145208297cd8827ec2f0e172704d382f5c106e0bf10618828c579621679045087a142d26259afcd8c7e8c9f0db9b18600bbac5e3626c2f54d8c7c85796216934e587c6c61b0e0b870bc3833ec2df609fb060b8345cc0e60b8d0fae85a4c1599eeb18604827743fa20c31051885a24188e0e47067d827ec110e0a67048b85f5c142e67db05c69436c15fa0a54c558c3025456216890623833ec3d2e24d2d158c26743fa20add1a0d82fc379630c0139478318339630c01060487d0415827f1b04fd8391c2e8e60731a6985a243eba4034c258c350d7441f8b1f4588350cf98ee93150587a2c61a9ea0b0d458c277413266a950b667c2c62d860c4f0bd78237c13fef730d058f1d0446ba80b1861d838ec1276df31852582d2c199609cb6798c2aac1196660efb98c5d0d8e81b731c3988337c3dbe0d5f05ef8350d326187319ca8ae885e262e9316498a24c5c981ab3191aeb2cc618760e3b052582d2c13960aab1f6a85e44593a0d11245b7f4c61c6aa13104cd8366c17361f9b06c5a34c61496094b05a58332c1156) (ReplayFast.packedGroup 6 0x17e30f7987a4dc752090f24dd8283bc1335a75458c6826646bac09996488272b013317b95f8c7fc662e860a5edf8cc5d0c2fbe0dbf60a47bc663fd2682ed78ce60a410e217f0c78cf0a243cedf71984f582d2c1a35d71984ee8d34c2d26763733ed823f5f6330ab33ac8a6c63b633723f664466c6613ba1fa3043e882ac19858b198f7d8381c2f0e172704d38799c142e0b17044b8315c106e17b96c8c9736d9a31ad198f689d36b9a33f519468cc5d0c177df519927e85d0c3cee0a5f199e8a08c1c76093b05a58332d9e61d919e89883004181209dd5b0c825441aa20b510b8782a3c149e094f0f479b0bc17ee8e1906c796f6d5162087d0f69b81231c330b6d24c797c1b6c33080159b49595ddfd2fd690b59b85a574429c19057185b8c13c60a7305df82f3d3f220b6d0454859fdc2225bdb4bc8ab7a475460d9f490887bbb3833c631040485acdffa2afe9043285994128a08cf05b68597d8833bee906008374cf53676af4bc8822cc3ffa1e7106f785f8c17261f810f8f821044c4671cf0525832f4c0be0d3b0bb499a1bdfd30cdf50746bfa7c2d2ba215918bff43efd3921106cfab7a597d2179905cc957dc18960a4b049585fac117608e30fe1b044397d308010435831ac2cd60a4b04a587d2c189608ab070d87fac2e5623314508bb044f9b5ade985d28599533d255f70435831ac2cd60a4b04a587d2c11560e1b0ff585cad43d199e986258392c1a960a4b04a582d2c125617eb048d82aad43d3297d4508707a610d60a4b0b3dab3a37dd30801040485acdd9d2df017e74829141c8a094505d98297c119e0b6d0b2f96f6d24221f1f6d74d143cb75e086b06358292c12960e1b0ff5836eda9120ad10fb882e0414320904fe74eaa4440ea6b7b474894d6bd9d3cce944746b3a640ea6b7ae674c20242d660a4506a2835bc1a46e9c95c74832f460060d6931a76e3a61876093b05258332c10d608cb20dd623a75522df01103a9adec8376fe910fb7683a6167a0dbf06e7ae22574420b6d045d82aec14fe0a4b05a596f6c18960a6b0bcc82e65f6d28b6920dd85bbbf6d30c013b57879c52f221f81048f8210467218b698400a4845a5c1b3698b5985dc586d20b3d0b39af92386d3080146b4bf5a62fca1fe50bcf85cfc16021fdd7e9885f7b1ad30c0160b485fc43fe20a710fc082f042d821fa370b4901946a6e0c4704a3833ec17f61ee70b7385a341b3a43cf1c2e785a6188a1edf7260705a74f521edf6278a4ca4979e0d8d4c1490abc1a3eb469143187bbc10f209dd0fe2b31a42f3ada6906599ef6c1565da698600827743d661fa30b4682f9c2fce0cfb0b7d8209c126e4bb1043e8a3843da60c830f7996ea419821f410fec731a6181216894a54bd72368d30c0906ceae1a42d12f5c94f94a52a43f8af4f0dc34c300413bacb290412bd3c410f21f230408abea410fa1ed306598320c175a1f2106f8af2c5de020cc14bd487d1b5f5309dd054992ec415660b370b7ea5ea617f60c270fec69ea78c62e28925e7836353052eba90622b9303d753932955d4c20041012ef290528859443e12bda904c778ea63f46168d06da958e4173a16f4ded4c7accefb60b734f948243d0b521fc506f98283c11661e69052985e646692e4a0c2d4c3004181209dd0fd18fa1d295216890bceb3aa42d1a0d1505f385f9c1c6a0cfb0b7d82554168e093725d8821f43da6cc2905d673aa6181209dd455482af411fa4bb11773838dc126e0b37067d85bec17f60ce704cb8379de6520adcc554c27743d66087d147087b4c190617e30f7982eb493760df10507afc0410220d470fa3833ec17f60ce706f38e17329530c0104ee87acc3f460c4704a3833ec17f61ee705f3838dc2dce168d06ce92ec410fa28e10f698320c3de60bad1c2e87c843e82bcb0cf94edca413b9ef2984eeb9304efb697290f8fadca63d260bc5610865ca6b75e450f3eed821ac14d60a4b05a5830ec1796256b0b329537b965317d106e2b97c3e653385d055683124d85d93298b389dabbc653168f631868ca62d66d7c967e48212db252e5294694859cc1b7e0c8d5638634a6101285290f8485a3c161ae470f294d05c50a5248f106df614a752520a5f5c94c5c35c981d929c118b13c5a2529e28d494c3235c512be296f14a08c5a253167104fd85c9c134e0a17044b820dced5dbe29cf14b78a695e2e4c0cf14c300413ba1fa341188942c13f60a870bc385c9c154e0a17044b8315c16ae08370f3c836353052d4290412ad0a43d2e0997067d85bec168e09373bed85e7497620cc3147087b4c1906fc316614d6ea41be21f410ba46d0a62f3a1edcea14c30243d6616893bed8311c19f61e970f6e87fcd6051982986008257410e26c2f04d682304c55db0298600827743d661edd0b6e827cc51c208b30b7e82ab41bf26c2f0460834c39f93bbc906a787efc1bbeb3c8ebe4c30cd7792ebc953e4c5a3c191ae28906b68263b77930dbf284ca6f26191ae288f5e4f2f2414bee920e5e4c3235c5125199227b6cf26191ae4c0e9e4c2d0d6cc2ba20f1e4c212c80eda3c98400822a4a02643db04f86f7263f7208a93aaf677268a6e09fb2d076b727eb922540e6e4c30043e420970fae4c311c1c8e0cfb04fd85f5c18ae77dae2e4c5b6c3db6f9c9852582d2c18960bcb2a6f7a7262d460e19150172726181209dd0433834dde0a27b5b3bed82a242f8a1f5d0beb87f5c186e0de5067d85bec17f61f250b438305c2e2e1667047383635b5921ed5043e978dc9801dac98600827742d6a7b99043e879543da6178104b882eb32593450f207f78b2610827e5ed164c300415522541046e8311c5d5222a9067d82e4c1182088704987d3262cb69b490f2d753261396086b045d85e443f220b990fb19e3dc120645f6cc64f50457441e8c98b32895ab51930d436118723262e8671d15c447c326188e0cfb0f4ba45c419b9e0c9b9cf925bc166a0a4b1d648312dfd01df498fc885e443dc20ae13cbb73d27ee922e6b2e9f7dd2618760e3b049d8292c16960ccb04e582aac1196)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8f0b97aa3e63f7288f8e47cc323588f188f98446bc3e7f2c280b1199e743e7eef241072a9b83434802617b9199e82d0c18760e3b049d827dc1a9edf30c7bccfb551691f7798604aa5e5c4f2c5794ebc82235e6f283992c0795f8c10e209650b448c73c188e0aad1ddb7cde746f21e770b4787ee532f2b928d1bcc5ee51e3284790ba1ae88482e28788cebcc20042fca1fe5063b8223c16021fdd1c6185f7c3f7280997e98715e618120a89304696954121a9979c78c8b3f50131a97986049969cb0b6fa7948bc82a24dba991798604b69e59cf21ff10bf8bd9e42f6216890723827ed5cf316932b2f739e61b0ed23968447d9e618020c310fc0823ec9a4e0cfb06c391fb42fe1fa79bad49b04da511da79f828827ec3df61787062bae5843fe217f13609bd7246a6de279f83c822bb44f30b437fc8709e672a24106c13ccdcb440e9fc798ba1b6c6378f31f3f06b9bcd2338f308354ddc7b1e617c23822d63cc24aca7f6bbd0c63cc30ec1c760a4b05a5822ec12f620752627711e63f728788c23cc3075c511f8798b328fb54665a353ccc3cc5dc460ce3ddd489c721e62dde1eef065e7c1e6100209a906d485ea4175e086f0ba185ee55f7220750b3d8292c10d67a26d7dcc2c34f44e086b05358292c1696167b055d87d8c11c616b30711879cc1616685acddcc20043ffe0c3305c58350db3721ea904d4836a4196e16b70407838bc2e5e09af06d782ebc10de0c6f6adc85aa4169e0c8d5c9c756e78b720b4f0fb682c34844dc5b98bb885ee4161ad93912d9766e62d661fff6d5c8338c15c616e3053982bdc3dee164f04a7829bc117e08ff057fb3ae4179e16a90fdc832355271ceb98fb6989642f76087b053d8292c16960ccb062582f2c3e560c8d5ee476ae62d661fff4e5c859cc3eee0cf7052787ebc167e1f7f0f7f833fdf972a8c906e77f2e62d521fb90646bf8e33973a8c9625ca52e5e9720b776c187d2e63ffeb8b90bbba22e329731fff05afae2e42ebdc4b98fff85e3c3f1eb8b9d29cbc2e42d5208b706fb8233d11731fb959e47c2e73e7208770f8782cbc18be09df0667b94e5be728d390f2f77ce62f729bc8cf9cc5ee5ee7208b706fb8233d50a1f739d39cbece410a217370b87aa1434e731e610f9b87edd50a1fb39fa9cb34e556720c8f0fcfaa1435673dd390687834bc11be1f0d519cae885c5125198d19cc7eb4183a17ed0b2f8924c12bddd39d42887fdcda1e81393c43734e6161ad130c69cc35b4d39df5398b7b8793c2dbe0b0d62a4794e63f5a69ced29cc5a3c3cee0a5f0bdcbfe4372731f6d2de3764e63f5a799906b6a0a235273d639051985eec10f60a4b05a5be2232273080104048314414a24f1ec09cc7eb54f91fe39859e85cf41b7ee64906a1bb2042f1a1fad0fb6a0a241b9dd6398fd687db4d332e28905e7718e63eda5a96c31cf6c04c4b1fa3984f08348dd731da3986d18f8042ec60c03053e832f3147316b30b6d9303c3db5d2399e739b04b24733d2d3609788e7e872096d2d8f973bcc99e0b33069994a9c3ca60d5304358292c5715f4399198825b411560a4b0bdd82ccc1a661e5306a98a42b70730801040482b4411a20b8106448286459860d790f4c740e615ca9dc8c81cc7c6c19360a9b052582d2c3e960c4b053585f2c2e1a60bcd7ecc5db4b9de64cf040094ebca89ebbd905c079f6614960ccb0625822ac3f96f260ddecd43bc2e520d29119898e3c1156280905258834367b308010fff82f942fca1fe5040a8305418ee1677044782a3c3e5e085f051f838fc1a7e1f3f0580822043fba0e3d7cec824a5fdb1f9d9f8ec85f7c71860e3504cd8366c17368d310fcd7c7677db21fad0fc5b0764121a6c573eab707662e1a6c573aeb7fb662e1a7d56df6cfdb643dca0ce506869695c7daa0d0d204b7db67e6b208a9436c85cdc101e0a8f32679b87b0db30801406c85f943fca0815063b87f75e1b294d9496c82ccc2e1a3be8c96cc5eec10f60c7b053d8292c16961f4b0665822ac1936166b0f95b43643cca1ef1060282e6329b308090b59879cc2cf60b7b05258332c125617bb0f5582ccc3de2201917447c3662d6609b3606c74366101228290f78836245d11c0d98b86930db01b3a75939a7a5d6410025cef3267ae884a0269a21502c8f42d6f321ebecbacc22bc191a4226d3acfed65bab297995d107ed663fda0ded6eac82005ff3209a905579dd3c2d5df359deac87aa4156e0c0f0f9785d3d40b2ba21070e832bb7ab39d596eacc5c35a2619d59f02cbfe4417ca0a8f0fee82b3d08b20e1d4d2c8227d6cb2d159059985eec10f60a4b05a5859ec157609251a8f87d14111a5366e8acc202412a60925069985eec6a3e0a4b0fa2825e411560e1b0fbd9a26c191216c926f06d9662d668a5906d287e947daa351f0f5582ccc19960c13264b669662f0a1f8b2083b29661a1a4d36c52cf49641826f859059974966101216b30f39859ec16f60a4b0665821ac3e3617bb0f55834cc1666e4590644838943cca17791180791663e8a1e65050282e6308b338c326617e1662d6617bb0fdd821ec1496094b05a5822ac2cf6177b064d8fb554461e059e02c8200340b30c8d68407016613520da912d97fe661002ba212e779933ca0261fed06f6a688410feb79985589487c170197998b869089bcf331fa51f6a822ac2d560a4b0fa587dac2ed6326af5ccc7c441746aee10bb162e66101216b3052283514e9bd9399860083024106217d11b4460e66100208090619b8264130208510628829442ca217090f8482c3c109e164f0480828242d1e17b90ba1ae88575326a7504fd87bec2f0e172704d38799c142e0897041ba06638333e28906fb606678d320df77144a4ca41b1aaf19534cb9f4496360ba5103a8e58c12f60e191fb569a66979eaba8e34cfef44a93653fb04956ea6618121eb30fcb8215c18ae0a570b2b833ec2df609fb05fd87fec1b0e0a670f7382f9c2fae0e370f8b8391c15ce0e170bfdb5c641b1a098f05b6837dd5e3275a90b4492f3c104a6f1b0fae92ec5f632) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f776898a82644ac1caa5c1ccb7c93154b17435d10b8a941b9e0df743c478a963cda0d7f05c7b11e3054b1fff04e682bb42db609db052587d2d5522a088c652c374c2d269430da52c5d0d7441d4a5840485acc148a0e4504a283514176e0d0f069787e7c3ebed12578528297b114bdae904007c296191aab254f92a8295c14b1771423c68296119e08a95c92879b5f24adf25ae1b9c59b3e4b08010b2faec94119e08a905b6ae88446ba0c3b049d8292c199609cb04658d773764beb252578bfc657441eb25c1ccb64a3564bff195d10af4942cbe4af105b6a0e64119e608d2c078b3ddfa4b97290f8f6f4970a4a17710454879b412bef92538b3bd4964a1609fb0b938269c142e0897041bb10630a4be48904677e4970732095edc92ee88446ba0c3b049d8292c199609cb04958232ceabdd125841aa5f148b7e0d0d4b128233d52f20def235f85bac3dd60a4b04a5821ac1c960a3b199e8e2f32c4b17710454aed258f82c5c9235faa094667aba210bcc82e642cd2d4c50f5987ffc139a7937047685e35d98acce9441296ebc1c326c130f8f832f43f2e0a5704e28308c6eaa0cfb05fd8ee8c3f8e08a70f9387d843cf21fd90f79837e3504b086b7ce4829ab104bf7c50fcb8315c19f609fb053385d9c2fae7b5b0559832cc115a16b52b0087a4c3caae2c90f8f7df1613bac9c904fdbfb132f8bc7c56ee279f163fea0d110b6a71f16667a0c3b051d824ec1496094b06658272c3ed61f1b0f758232d078a08cf0454879943cc654dec1e2da54d17324d27235f77717744295c534a99969c121acce92693837bc54baef18cae2c27743ffe08cf0454bfd14121a0cb50f9aaed258b92c7c1235fb5314139a08ed0bc6bb31599d2cec504fd8315dfd8b2b57052987b4c10fa0c7d2dfb832f39d8b08010604834dde0a27b5b041282a243ebacac50bf187a4c3e3e1ed13f2f82be414025e28e562c27741566080b0beb85c8c19f61687060b85c5c3f2ecdc906c6821f43da60bacf662c374c3e4a2b5704fd8219c57cef050ea62c257c14da165f060485ac599d23963070c832f418fac0c50f8f82e4c138a28e104fd8391c10ce16975d229fd6b818b7e5f36b79f0dbfe8b716704fd8315c106e565f360985c34efb6095f05368597c172692c90f8f69d16101216b37742a4615708a0e4505db8343c1c5e179f0fcf87d7c15be0ddf05c5a71e414be1fb97aa29c59c13f61efb05a19a54c119e08a9481c8a58bea8b090d0f9a82d0d74426b2d4b30b7a8591c22b6b04679a54d330208fb057d87bec1bf60def067d85bec13f60bfb06a38229c2f4e1f170f938385dd48a5446f722c5d4cb75e0e3304358384c1496fc9105158386c3e7616a36ea082b54ba79ba45860482a24ff0ef870f522c7ffc139a0ced0bc683635e0a27b5b041287d741bca1f250f3cb91142e921f6156228292d5381ac4584e5821ac72920d9132db859a413f21f1ef222c37c42fa20bad0f8f8294c9135b845d822832fc2cde09f706a7837fc17fea4f8f822cccf57251b045840082e2dcf0a09a905d7821bc3f729f84ffc2c2d0c46022fe114b367e161686230157c2c21ac14d60a4b05a582235af0b167b055d8a59bcf0b9b850f9e82bdc2c9e1fb93009b6e16111aaff0cdc2f7614167a1f77042782f74187a1fb905a18c355f92208bb73ec87aeb070b080104c0a71e42d1ddd858bdca361417ca0a770647a23e31b0bac055ac27d6161686d130dac2c20041012a98504c0829442ca2088d05a19313c11760a4b0b3db28c3530b088d58c2b1d0501622e6ad8c2c7f749a6dd1858662bb1e3230b1ea9055b87fdc1a5e1f2f0fd7829bc3cde17b9627c7ba170d0a1ea9055b87fdc1a5e1f2f0fd7829bc3cde0b8b0bdca89e30d0b08017b8283604196e17f7071785cbc175e086f068087c04107a093d0b37a71e4171655375a427f216172217630b88837d413460c890bba832743ce5f48584f0a1503690b1fb97042822a50db27a270435831ac14d60a4b04a582d2c11561e9b0b2d85a6c18b60bcb064d82aed4109e085a08382d3b410b176d04b6826542daa0d0d04048238c3f221ee10bda9519c1911f705e682a74143f729b05065f827dc1a9e0dff05ff8377d91f21fbecd82c2e2d460ad3054e3c879dc72a2ffd15d1074c162e7e38c3631c85f7b460bbd051c6182b3cfd2e17dede82e71e584f21ecece82c2f943fbe9c79055f73416106a80055902aa41417ca0a77064787e7c167e08bf0bf782afc1772088d05c5a8413520b1fb9608282e2da20a0b4323fd74417a7920acf20099041b420b637747bc70416197e09f706a7837fc17fe0ddf447c7b8162d66096b06b582dac2ed60a4b04a582d2c3e9608bb0f75838ec1af617636d1c8efe3340b0cab0b558252c3e961eeb0bb58ab83640b9c05065f827dc1a9e0dff05ff8377c2e3e0bb9447c7701783d20b98ce02c2e2d980aac0585a1b7563980b1fb9520282f94191e1f9f059f822fde7f1a4058400b8015a79217e50ff282054182a088f049f85cfc160208810fee838f5200b401378ec780162f3e1f5f056fbbfe3000bb7f905db85e7c3f3ed9f906ef7bfe6115298c928af8b9ac59221f1adbfcc20041012fbf904c085c24191ed9f906a77efe7c7f20be5053b82cfc117e0abf05c5a4fe5e7f31fb90446822a59e9193f9c37c85b3bc7f3fdf9059e87dddb3f20dfefefcc20041012e6f9677ca17e42d02096106b0822dc13ee1fb90446b44c459cec0991735617e733f217cf0567b67e61716d3c8ccfcc7ee41152170d0400bc3e42fca1fe5040a83054160208810fee838f4812dfef98455afbe6149609cb6fa467be6101208ab11fa96b6b9df31f3d057b82ffc171660134c6465be6489209caf37cc5dc4820e6013617c61be785f20b3d0b9e87ddc109e1faf059f87bfda5f20dff05a19041ba5f3a97906df82c342f72fe48e17cc27743d66f4f905de85ef41bc60be30b7b8793c18debc78fa7cfe3e43d520ab70ffb87cbd49f31fb9427c713e61686f960c27cc5c35e1f1f8f9e87c82f9414ee) (ReplayFast.packedGroup 6 0xfef95da4b7d2525aaf74904e58372c1496094b062587b2c1b56096b04d5823ada32a0d1f042ca4e5590f208795aea82ffcc0260b8b431c6d7561096e9d50572895041c8e09fb062b9597c56aeded523edb2553d3abe0d57eaa6a757cdaa084b0446a7b5416feaa650b3fbeb5413f6e0d52b2f82e4db6ca0d9eef6ac2b955cf19ed5e76a9683d2472b2d4e76af83551dab823104fd8315c106e6c133bed79b5617fe601305c5822350c71fad5ad07981cb75ab1f850f499597b35ab1fff0f4d8596c3fb616d50f2e87fd365ab0ae556e474b56108a65a6c96ac22ec3d760a4b06658312c11561fcb2753773562d66090d447c87b0c13860dff05c582d0d88420d62ca6ac5acc3fd20a2506828346c71fa0b4b04e182f0c13d60938d46ac202415f208d10568832246542c3550655783562d661f3d057185b8c13c6af5505ff9804c1716db84d7aac21143f0a0bcf06cf822a597d2088d63aaafbe41895c755a337bcd5413960dcb05258252c11560e1b0ff5ae0e51421f355840087e449d4e0ae1065582e0586ab094b048dbb043faab16b353a2830cdc62a1f3d045e82b8c2dc61ee304f1831cc15ee164f0bee828f42f66c09505dfa1a541152170d52cabc55392ab167f553282dfbe2abc4217f7cb1725e992df4904e58372c179617cb05258252c16961f4b062587b2c1b56096b070d87a6c3fb609ab047587d6c16560a9b042ca4e5554aae7e15d106a956100208095e2aa21541a22171105c0832243ea2fc5543ca859fbf8ab169516906f1561002080904d2b91542cfeec11071282e0419120ae10b689ba9bc8ab178d0400820243ffeec11071282e0419121f512a4d9e55c13e18855ffcaa1e543ffe167f493282c15d8221f310b6a986bbff2b080104048218c14c61e6543ca859fc160aec110f9882e0419120ae10b4a87e246be987958400820243ffe178d0582bb0443e6216b105c08322411da1f5104f864e5610020d2304f08d575a30a0ad904b48c50410ca09a5119182e04e17e17630b9885a6416420bf505e46965704ca09cb06e587f2c1496094b06658312c12d616eb04d5823ac3d76d1958f8882e8d032a0d23594a82d8b032b080142a487e643dc20b39733082694174a08190fb185d8c170216990fa89c12414ea0848c34ac2f3c9efe65a7564abf2543e22df4904e58292c2dd67c12d94ac348c13c2fa3905d28219484d616990b6c7f2561a3ea979065ab7d252df2b894d64ac59941b4a3ed5624a8347db4caa9790f779349cd2a5c4958f8882e8df4729a04dc4ac347c10b2a97934a9823ec9a4e0cfb0f7785f5c6aba1e69055987a4c1b3dc095841a832356e2a0bcf705285d0d74425af141ccbac955f12580edb8ac22a51a32ba210f3682db5c2220b7f0b3fa0e64e2ce09fb041bb3044b7b63aa37bf487bbb662be0a541cc96bc3262b16b13e5778c561002c115580a82f942fca1fe5040a8305418ee088f0f9785e7c127e0b01044087f741c7a17b9428a714562e1ab184c28ac2234812e4d3704548fb54159e08ab06558292c1296099b0f2da8454498617ded08aea5e4b32dc115840087aa413520da905d4832dc2fee0e2f0b9782ebdc4f21fb97e0a820bc111a8a1505a7a1be4d2a64d271ede87f3c7daaf4851a1a822ab142b0809045487a6410d60a6b052582d2c11560bcb26d37f056111abc15840485acc3e220ba3733085bac3dd60deb05258252c199609cb045d832ac3cf6095b1f6a881d4172217630f708388c2f6a510706446c0562f72d015ea52a005414ee0c8f059fa23e3002b9fe5055b87fdc3f5e84f8cff2f21941a1ab7e4d7f2c200410120c5105289526b6fcb08010404b899537ca096106b087ddda262bbe586c88898c13959be58400820251dca0c51052885944109efde549f2d526c12560a4b061d8ccf558f1fde586fb9969d53ca0e0f437ca4204196a08fb2693833ec141e17d71d068348c156616650fd285f8c3d26090f32ed926eb53cb1f1105d1bdb9440ea28230bc8836441b4a09e15f7287d8c6dc208badf72cccf5dc0a0a3b0fcc8252c3dd60b38c772f6b9539c9f6e58b3d825ec14960b4b045d838ec667a0b6321538348c5b41dae58b59bc3e413860bc305ee87c458842353d05d282ce458521eeb05258252c13960e4b0655aa08339cb16b3787c87b0c13860dc305e1830f43f66091f7c3cb83941b9ed2f932d39a54c196a08fb2693833ec2dde17d71aae82acc3d261e6904cf78397cacaa36506bfb7d258842f4c904e582f2c6a7a0a4b05a582e9417d60e1b059585ac536ca5013053c82c141b9a0bcd0ffa76d962d629b65efa4bfbe5504a09cb05e58292c16960c4b070d82cadd4c9a36584e6b759413f60c57360996f6bbacb0e4706cbb7d25e99209cb052587a6c3fb64e9773e282833cacb0a7f5532835fdbe92c4217f7caa09413960dcb05e58d4f41496094b05a58219418960e1b047587fac1656ee6504fdb2994418616eef732c200413ba0c572b2f8ad5c2fc61ed3043e8364c133eb8392a4d87be574cb0cb11355769961a4609e173cc7a997707208f0d532c29b558c9ca65bdadbc14410ba1e8946328b6cb24cb0a6d51e4789963cee168f06dfbd19304cb1f910bc88f90415c21ee104888ca8358cb558f2337a8f2318cb0c254f7c7d1961002e329199e830ec1c76093b052582d2c199609cb05558232c7daaa300d432e09e42f31c865841a82c35574a9ba56144820041012fc79062882944131eafa506fbb3e9482e2b4a4d7d2c2db530f1cfa58604a0e65d64ad2892c0785e0c2ce20871304685a24afc60965687c8e38b374b1f770427bf923574b178d7052aea956b4a1f7704278373c2e86ba210f36835fd0732250b38b3827ec2e4e09a7050b8225c106eefe8dad2e3c65234a0df70ba1ae885054a09cf391f8fa1c1aaa0e350400a31e4162a1715065e82e041232dc04c8d2c20041012b6a50628829442ca20901050485d0d7442e7d10b32881d4aba608f0db52c5d0d7442faa541cc9c59c13f68ca55f747ea97c54aba20dd52f2a95154a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f0b87a4936151e0a4f04a7aa3e3849b838d0bdc87ffd709a0c4505db87edc1a1e0e2f0bcf85d7c3ebe0adf06ef82e2c1686d3c94b3085aa4119db84d8b5987ffd809a1f3d045e831cc15ee1ef70f6f82bfc17fe0b8b49c6ba033809b08016bc6826a41b520baf0b3782e2c16865a26e7c6c21ac14d60a4b05a5b5e13af1be38d53c6bd61413eda78dedc6824fc197e0b8b2009acf63b71beb8d0427b7353d71b1fff50a482c3c3f1e0d4f05c5bc1d5271b16a969e478e363cc21f370b3bb7353071b0c337ac6879843e6e16b70fdbab6362ceecd8d867b87bdd51f1f58ddcc6831142f6e0b0f04978217c19be1edf0fdcbc3e3731bcff5042582a35591a0ae506b2821143f0a17b90400bb235081ade8d064085a043eee0af7500677a361002e375463a85f943fca0815060a8223c127e089f0567822a4c22e5167103a822ac19560a4b04a58272c2eb608bb0f2d87e442f220a1149baa8a362fc60b733fcc85fd42ec61e750b499b36bd91b0e2f603a6b236101216b36b06836e42dcad88d0522839141a8a0e2f0bcf87d7c15beb7b4ec46c2004101216b35046826a41b520ba9065b85fdc175e086f5f5a6823610029f0d0b4087ddc15ee9db5689867c379e1a088f0b9fab2d39e1bb70d069e8213d0969b70d8b59a543415c609e30b27b4035f4f287f55e86b6c361b3ee30d0f77821e41a3e1f110ff482894f826f71915fe78c361a4609e10ba2879a5966a0cf8de86ed434d8261e93055985f5c146e0cfb0ffda46d36a1b1f97459a8595b2a1b08010404a23e418a20a510b28bc1d5f4f287f56dfa827ec1a4ea9e50707821e4141e09e146daa86d42fc698c95d9a8ccf4121e0a3b54a49585c1296169905298246c2e09d60d8bdc820242d66c20d052283914128a0d4505db8343c1c5e179f0faf82b7da24aecb50b548391c13f6bad5603a70837faaa09290b54895041c8e09fb062b8ad5cacbeded50bf1aeb55bfea840d7406834f43eee8c74c206c200413520da9065b85fdd0ee9e80d840082025a01a0c5105288593d40e9d00dd00682bddc01bebf505e76803610020809447c825841ac2b374effac20042fca0c15749a82b3b9feb1fff067f82bfc2eee1f8f06d785d7c1c7e1fb950a461fd61c8e09fb573cae583b7eb178735fdae583d7eb08a94bea6afd61686ef90e5fac223525aa353cf9fac2794b41db3f58fdf8e544fa5d93f586869d4ddce41a3f5857287e143e3ebef504a18310c667a0c3b051d838ec12760a4b04a582d2c199609cb049585fac2db609bb048d82aac119608a95ee4b87d524ca16b104498e58d6c020cf8f0fac7ffc11da26570f68bb044dce1bef5840087ffd744208a92dd79143c10d60c6b0b358292c12961f4b061d87fac2e5609db657a823b43da208f15d32823e395eb16b1606262bd6119e08450b54b829507324af17f8c9ce3b85eb1f3777baae883f9eb16b30f9e85b8c13c60af70f7b8593c129e84f505df6d3d71a3283995d1082dfdbeea1e6d05e7613d71a3290f5047282b9411ba254106238391c19f609fb0beb838dc89b590f5dd10b7dd4179e08a90f3682dfd91228398efbac211566299f7585b6a2293deeb0df760cc8211507324170fbbac2005f6ea09a906d4832dc2fee0e2f43bae88d4169dfb7584008202580ea93750b40825841ac21f77057bacdd6116e2823167364dd746eae3758b27b835346eb0801463a85f943fca08150b3b8223c151e093f05678227c11525167308b9145c11560cab103a82dbc1496094b3eab824ac2db608bb0f2d85e0c16e609dd0b5987ffc3ce67f9904d18217418ba1763061f87f0df8ea09fb0f7d8285c162e0897062b8795c106e1f330f69821f5c4ea8a750bc687e5411da09f10ba89311b14eb083f06c687b44135a0b312a4d789d61802173504eab5f542ff9fc7586639bc6c69a60e29041f82cc43da2549ac63ac5acde0ea09c306e18213c187a1fb306e7be1e4133e9b656fa487cc4196216b104e58292d35a9f07584008202511f20c510528a81d727ca0df6e03ac2edc1a1e179f0faf82b7c119e1f1f0454aa0958f82333d2dd76ded7e76a0d6f043c837bc8d7e1f110b7587bac1496094b04e5822ec1476333d746485e43e76b0d23106187dac11d60a4b04a5830ec18d60cbb199e9989c2f319db5999e830ec149609cb12b0636d63f46165904f089cb418f2ef35041ca86d5736ae0e15d106e6d62f06333d0559aa5242fae0a370f34833ec3ff6090f48dac23ec108e73d6d0dac2e9410ca16651ca187e437d6bbc150417821e43f9e0d2304f0bd214e68e1f6b047582bac1496094b0665822ac2cf60dcb065d8296c7daafc84d55af1085be92353d04e58372c174a086505258252c11d620c30b77821e4123e1f1116147b2d64a82e314d65ac20042fca1fe5040a83054127e0b01044087f741c7a6956c25ac5acd11f2dae505e18247d884208791a9e85bbc10ca09e11c1187dac11d60a4b04a58312c11560dcb541077cd6151e0a4f447c7bcd618020c09065a82acc2fae0a37067d87fec11f6084734a9825441aa26c2edd9ac27841a4617450f349f83d966b29d5040d62cd619f61ffb06c385fece7ad9335e19ab8cd62d6ea3358b3ba23e3866b178b641ab08d42ee2b235569a8217d09f1ad35c49a82004115284f90bf2830558a2ae535ad07827ec18ae2b572b2f85a4c3d2617e3749adbe5c107ead19044f624d61002090d045a832d4115284f90bf287f94102a0c15058082205630a516712a0acb5411560e475164830fc149609fb041f829b41256085b0bad9597ca12e6a9704f887a4c922e1ed116006c8d6100209a906d4b88d62e1a8a14d11ac24351429c2358400ae0d413520da905d4824bc169ed2d50b5482435822a1e995e0a821ac105e0a4b043c822ac7daa3dbcdc1ae23e410be1fdd056785aa594b1c8358fff836bc1c7e9fd5103a859ec12f60a4b05a5821ac1a960e3b6feacccf4a6b59fd5ffc88ccf41c760b4b05558fb54d6ddb7d58f989f423afab1ee90fc065f5709f217dd051eaa754121a) (ReplayFast.packedGroup 6 0x1fe5058087f742e86f1ece28ec20041302f91d8ba1b13b3723b08010404ac87413020a510b288323c2d1ec4ed550e837dc1c3a16a977569a54c1686333d06a7830ec1476084b0422b4b541496094b779a8b35c2fd6091b052987a4c2e0a0b05048785a64134a398ad50ecccf418760a4b0495abf93643b9c6d5ef6a88742fbe88f8d10ee23e4100217e50ff282054182a0b01044087f741c7ab41d04259004b683b941d050e9004b283beead2009830cd93da0acf045485c35d03a0ae576367a076b2ae0d650fc28227defda75d728b3822ac1956611705258252c1396175b045d8796c2f221f910508a8a35eee9f7ed840487ffc1b160ba50432881d42cc639430b3d82dec2f221f9105258332c3dc2092b042d82f6c3d560c8934d3825d419920a9d0fc69526b7bdb0801627685f943fca08150fee85f7d94da0cbf042582875dd5ac9ed0567822a42e1a7d57103a82dec19961eab28b3727b62d520845652c7c7b62fbe91ed6536832fb23db084b4f7687eb417da081d061f820fc3e1a371acf76c323525da0acf0b5482115faaa4d376dc4821e416de24c304cd82e6c14960b4b0455859ec17960c9b055d8fb5440ea17912a3b87e4325db08a9071a8266c1b360b9b0fcd8292c12960b4b0665822ac2cf61fab0ff582f2c19360abb0f35881d4e4adc4edc536a63b410a217370407a23e331db08010fffa3db413520da9065b85fdc2e5e09af06d785ebc18def0790457abdb42cde0b8b76e688c035edbe34d67b6c2115d8d98f6debb6823dc189e88f8ebb6c7ffd8eda17770fc7ae4a38edbbb6d05bb85e3d11f1bb6d84008202534da0c510528859442e120b0f06478793c12020a0966b68353c17169c7941c2bb5b41a1aa7acf6b6c7eb41c3ada20e6b6c30cc1096e56d0fd6828755f5a168ef2b6ee5b42d1ef96d696abe333f2db090d53d66e5b6106a0c8d44b6a4f941bee16a9617a625b727ca0df7042285aa508f2d0155d10905c43ecaa3294118ba0c5b71209fb2c07821e42e4e09a7050b8225d2652087105388283c6cc6090f73e8879a550c99a6deeaca23e3d4db1e9d78646a9b61716b26ce536c2e2de4d98a6d8b5bb5eb3e4dbcc6d7fc86c9b784da173d0fbb82d0c8e26cbf4e136ef1b41686af853d136f1b61686dd5955fa671b617ca88f8f636c20d4143a9eace636c30cd67b18c6d8fd6a51b43ebe69cf052f651b62f72dfad0b47836fc3cee806d583685e35e0da1ebf05f6acfd41716afd8f836c2734ec9db06d9e858f9ac2d7e081d59fa82e2dc471806d907aacfd41716b8b8efd6da73c3eee0c8d76406beb61002080906288294530f24eceebd6c79843e6e1fb766c669eb7dd5afdad0f4582e2c174a1665103aad0b42cf61e7b05258252c1256091b0478837dd2102084521c58b35bfb5b8a394ed685dc5e0e99dad8fff837dc2d5290815d1087e2c989e8c79045d832ec15760a4b04a582d2c2cf6177b0535a06b41866d2d50422bbcd43dda2cd7052987a4dc9427faf0487606b61a9eff8505ccbd685cf099eadc99abbab7cd5a0ce30b7b8793c18de16df0f9fa5ab63dfea8f8f356c20242d661fff5526a7cb4188a0a45072282514176e1fb7068785c3c1c5e179f0baf87d7c15be0909058482ecc10e617b96856b67e41bbe084b696a8233c1a1aa3f53c9b914dc12be09fb7d6a8597c14daba21199e830ec12760a4b0665824ac1196a3c8e856c24a413cad03906ef8223417160b4314b1bee45a9919f2d8b5987ffde65a1f3d045e831cc15ee1ef70b278253c3dbe0aff0bdcbacb4125216a94bea82f3bd65bd9f905ff8212da5aae00cf996c5acc3ffef62d059e85cf43d8609c306e187ddc19ee084f05278337c19fe17b94a9682e2da792092965fa654b61bfe084b696a8373da0720d0d5716914dc7d86793704fd835fc1b2e24e17d6a85b742e3a0a7f042e829b5744217830f5a826d412aa091567166b8b63f0a8c74e716c25d44e021ff4fb16fef343d160b8b05d28219414ca1665103a8e50c2cf6097b05bd8292c16960ccb0495821ac1a960e3b0f55b08b42f6e9acce116c20058f9ad7cd7616826a41b521e98f616ec0b5b05a333d6eacb50b5685b0d4f547c750b61002080978228314414a21f37203b823c41bedd82d840085f943fca0815063b8223c1a1a5166d816c200415ca16a96fe685f94182a1677065fb94d4159ddfcdfbe6914dc13f6f3f50f3087cdde089f7cd84fb8353d27e9d7cd842885cdc101e0a8f6fea71f363ffe177779e67ef37619a17b955e6879843e6ee334d5e6c7ffd999ad3cd79e6c7e3c1b5ef94ce9e6e8f3410a2080f6f9a68f3610029acd4366a673413520da90bfba5733db9b086b05358292c1696167b055d8343452cd95cd8446ae7342cde084b696aa2854169db9cd85a1b3e34f44d99cd8400b5b342fca1fe5040a83054111e0b01044087f741c7af6cd7eaa822359d9a0cbf042282b3c115275d6e766c30cc1686f9d8fb66c212d200a0cbeeb66e23e41a1ad3c9783ab8f241a9d86cd84948279415ca16a9656666b36161e092f5566c217d11f1cacd84009683c13f645376166826a41b5217f771a670b361002accd0bf287f94102a088f2009bfb63599b088d783a7333610021fff064082a042d0217370bdb85ddd719a16a97c66c2235d019b8cdcc668212dee9998cdfeaa83435a2620b4304fb82115a019b0cd840087ffc1b7216e50f72833952e9a0c81054085a043cc217370bdb85ddd6e9af74dd602827db6e9b62330686a80332e9b874d04288203c151e88f8c3a6c20043ffea94d62a6826a41b520ba90b5b824bc1b5ea34d0b37988cdc69be23505a768d3616867a270435831ac14d60a4b04a582d2c111a08eb055dbd21411c61fcf0711821e4b336082ee2a6c7ffd729af94d871fa23e3729ba335447c8217c111aacb4d4a6c200410121fff0f408260418a21e510f9b82c3c3f1ed3c906a7988ccf26e45371f61837dc171e09fb1270981cd3192171d04c785e0c667a0a6d04da830ec122a0a4b0bad82933549b090d6126821442e6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x16a912a08233c188e0a47072383234cabe0cfb0b7d827ec3f5a0b6d0f3685f5c3d4e1f170f7d85c9c142e165f620c8257b27bbbedd067283234cabe1fad62ee8233d15eae0a5519492bc5046209fb2c0785e1c10e20a710ff8a4e65fa49c5dd8bb882db43cda165f04afbe495ea4afad4d4eee07757dba0ce50646b9e44119e091d5d10b7b4515eaa928c0eec5aa5cf2208cedf6ee7b7518daba20cf6ec7eb5a94a1f85042287c7d3eea08cedb6ec20d42f72c4dd061982e2c1686e2dd0454b59743e360c9b054d8292c16961f4b0625829ac2f96088d739078b763ffe08cf070e85aa574421f8b0686a6604d65a2b6b6470837bc10f2a7450bc29dfdc3e3eee450676713761bbe0a1d0425bbab501ba08cf042285aa4cb4e6953718a8243459ae0a5379daa5355a0820d6ec06ec5dc5b6ba0929057289504188e0e47067d827ec2fae0c5715ab9b04dbdaa0a533bed8597c12be0a6d498a76d761152d15d5d10b3575c62abd5d476a8257c14da165f7d6a827ecacbe0d0d05c9b01d37abb090d5da4bced48d7e087906b77357610021f850f8f96ebc8a1e0c6b0b358252c3e961feb0b95b257419621f7105c082da411f1c95d8400823c472c60ad1304974576667a0c3b05258272c3ed61f1b0f328798c2f22ae5d0fc2b01d35cbbe31545cc8ee0c10f2091106f7759763f7208a914b17997704baba5d0b61834fc13fea8f8dd2efa9743e5e0a6f462e7a977249a1fff692e833fc15fe0e3f547c749775b1ac25d662e8338d2d59c25d8f9fb317304bb1fff0f3085cdc156e1777047b85bdd98bb17b97a2e631763f5ea8f8fa2ee117416ee178f04d7828fc3efe08ff447c6117610028f9d06c0826a41b5217a9065b85fdc2e5e0baf0437bc1e4115ec4ed57ce82d3c1686166f763687e14145e53c70f4c6be761686cf6d0b3763e762d669c9d0f9e82b8c2dc61ee304f1831cc15ee164f0f6f822fd353a0bbf4e3c82ffc1096ad9d05e785aa4123a08450586b829569ea17435d1096bc5b252814970a46b6771a32e19d0f86bea743f5a0b6d0f36859fc16fec99d12a0acb550d3af3f504fd82c5c106eea6ce4ceff554855e0d1f043c822a475461eeef0cec7e141b3ecbe90bcc957dc18960e4b06a58292c12960b4b049585fac12360aab5bea88cc514220b79546a61a762d26fcf4fd4edd2bd74420929706466a76106af29d05ff82e2cc026c520f94ec212c143aeead75fa82f3c2d520845696abbcd5faaa1e936d866727610020809724e85a0412c20d610fbbb13b41a1abbe4f24ec5acd7a3a0b3d0f618270c1786084f066f82cfc17ba8f1d06e785aa5c13a0b0d0ba1bee03c13b0dbf070e87e2c1a1af879496a8d4f417160dff0422a12d51dc98f1d8bb8bf4741b7e831d06198212c143a0d0d0454ab8b5463a254106238391c19f609fb0beb8315cd826ded53bedb0c7414fda31dd55ab4053863baa6506bf60c7754da0dfefe8ec32359191bd1dce8e82c3d55999d1ddc8e820d58a3af91d040082f942fca) (ReplayFast.packedGroup 2 0x3ffeb23d0f5485adc101e0e2f06d785ebc18decc5cd91ec20243ffe9c3d042887c243e6e1ff70fc78313c3c9ecc5cce1ec20242d661fff732e83114148a0e4504a283514176e1fb70b87834bc2f3e1f9f05af85d7c3ebe08df056f85b7c16120bb35b6e8297d38f20ddf042585ee5fe32a9dd0b32a4f7415ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 55, 56, 65, 77, 79, 90, 99, 113, 144, 168, 193, 206, 253] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 55 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 253).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h253 : (2 ^ 253 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h55, h56, h65, h77, h79, h90, h99, h113, h144, h168, h193, h206, h253]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126
