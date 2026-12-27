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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 3959660571) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765)))) (.fork (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 64325524299827) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307581975)) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 128107132035209)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710733) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130305886822541) (.fork (leaf 139035177109789777520525452) (leaf 61028331806791)))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65427317923927)) (.fork (leaf 65426915254343) (.fork (leaf 65427317907539) (leaf 65426781003847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 1941613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 149311710749391465442230478) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186217) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 2007157) (leaf 68727597867109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (leaf 4473225))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506065) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4522451))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 117657945423896) (leaf 10201423896)) (.fork (leaf 10201489432) (.fork (leaf 136349643374616) (leaf 11543085091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 15033172003)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 1794115) (leaf 15033172035))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5e2644ab83b580f0007a303d6a3d780f63746609008fff2f0e21140121e0ecf077f83c7d0f220f27ba330480466b23ffcba66851102890144c0a28051503b703b7c1e1c07a507cf03e7c0fac0fae47d781f600fb40fb60243019b8bb6c07d2678e01f750d2009de263f9772914cc5de4429d0255820a887984388a1c490e2685891f54a1be41bec06fc05af816d816ce0ebe072b83a3c1bee0e4e03a103e9998221f52bb7c853902c48faa516be5dd103cc35ea0a5064a6211ea318810df83c06470f011c008e408ff6672525f8477016d816ce0fa643ea3493ca4af56bebb805dbe429c8162489e6079842e2108b98b7ad7a89495095622798798aede16c6211742d7ca52a8a1f028803e3daef81e620ac009de2ec8a19840d1c06162ed1a12a0ba6a8d8f4364a1b290d240696069781a440d640d3e02c4427387ff81e610b86095621172347c0b0a40cc169aa6b68871207bd4278145c9143c3bfb07c7b44ec2dcc1f750b8406902d5db76000f30851004ab0e5a5654ad46342c2075990ca456e72aca104143dac23b8bada84a4029d041510e228713437c81bf01d7c07510ead2c834ab7a06521b7d83e990fa885b2a8c904a82ea2908b9bab254636eaf156e00fa885b207d3356bd0df83e9a42c28193ab80c161092dc56e71fac213c03dac1001143e0f8f5ebb2f0a00d628d66434a034bc1afe0d4e2ea4a11a411de040e425b04f88200211e131a6845a648317994370a1a480d380d6f06c78299d18ce089e6e9d2287eb80d518d99d0983b4278011103dec277c0950634aba405d2e461b01f940ff93e2aba568f4f03d95d18ac9203ffcba4a07f903fd01f8e7c556368ba425d19431cdab487e7dd1987ff8219c1d9c076a077721de01dec09deba2f0f5f9f155d1043bb03c780f5807e207f781fe27c441001b9f0840d0256012b412bc0769077f03d380f5c07b0278381ea1b722dcfa03cb218581eccdb1b450f81e8971e4265e0c2c5b791ecd0cd66e4e22f3c0c740c76063b818f00ce2077a079303edc0fd05cac03f733c700ffc86902e6d01e7912ac05c4028801618a50657960617108b947acca4d24a04943a62c1730c161e5caf45af816d816ce0fe643fb3732520a8d5a66e5815f9d0df8074603b05b2baaafaf5400f8a84f00254062ac7bbc287c0f9acbe904cf2efa90d228693434aa1a480d2806960352035f80d8806aa2afb04660885084f6ab150c96af3f3d4b2117212924c1c1580b94e07fe43470c806128c1a400b845abb6bf581e7912ac05102ad2b59edaabe8c97b0db040042403724d102c0434021a83bbcb7228585a7dd0cd66e2f21798186e061c030f01e400fb207e602ef171e00f3a89562e41a1618185d03be0fda85c3068f816149e1e55a40bcaa1a380ffa85102b4853b884771717c0fdadc60433081a400b8405850254168e8b8c490544388a1c4d0df206fc075f01d44641a55bd1b7d971843f955aaaa02d4ca83fad6ca83fec16264c4d71710f0d66aab89c85602e289713d0800853e053f029fc080c0bbf06175bc7820021030185d6e46080084806e132103008a408a603c483c59b722dc2a03bea170c12ac5abb5952a18582f3287954370a1b890d2005102ad2a1a480d28567b4eb3235f80d880652064b828390a0c878444cb014b0d19c5e650dc28692035253faad8e16f79b8440fbe9f114f884200229f814fe054002a08101808100bbf02f1970590d20c802b82885c264015abb590021984b792079a425402c38b816853ab6373aa6429a8287c0f90dbf71d75ae6890d5086a95d1081a480d28069c06d701ba01b4e089e444fa1108b1455dde09008fff0346814b80a6015c046330614c1bcc86f6444f2227d0d240699043b81a900da006de06ab8122572ca8574424c81729163ed92a0800db91453f029fc0a800bbf07df36ca40fd2869002e116aedb792079a425402c38755e95c0437b21a641aaee68a12ac05109a530fbe6de216ca43f4c1a40b7788b5f02df017000fc287e045879b1d82c496e900f34895602881557d765848ed427801ed930c886cc436721a480d2c06a806f301a780d9206ea0ab785700113cbb8a113f04a802b1a1b310d9a86ce46cfa1a480d280696034c81aa01bcc0d5f06bf81a780d9206ea06b385701d49d6ca0b7188450076701e027c4410011ffe5b784256012b40ed20efe07a701eb00f5a8f5e03d893c1c0f50db7a07b321a38b3b64062b2c68510b6375b7543bc01e467c443ffcb6e20eee078fca4eadb721dd81e3d3e22080084806d962114408a408a6048701e180f120f27020201208b6b20795434713c70a1c0db5b02c2daf285af8170e116c19840d205b5345af81708b5f43c5ab69c0f166da795696cc7c1612d79415800b125b4869f201df512ad5e86a7c8077d4288025589e205405611728e8114de4a6223103182c91da86fc1e03213c01c9c072c03a101d2094c80470023901e09319a078462f9a259e985535767c442e5e4c3c1a3ad9341a3ad93c3b5ad7ad6c6627fd6c85179c0eef030b0c8e2bf4d6c790c2c50fa722f061626aed7ea829f4f8882b00170ad5e419866f342d7cb6288faf1e7287d284ef16bf41e2c07ed077396c01b60c8b1e2d8383f5d0b7c57e643474dfa82ce3c9b8d0b86b3d1fac85c02bf321a3a711c5780afcc868e9d1d3ce547778162604dc100109008451022913c31e6e4219c1d9e0edfb1b35abb6d6fa345c0d1c052e053305701b42c8de646f3a1a480d2806a40362011e00efac08442880d1c0eb3538a0b5b888eeae0f0fff03bea25588108c22e468f8f2319e3006e84374a1ba90d240694034b037981bdc06b22d6021984ab4a85102b3da2ddd3acc8652064b90a4d7afe1e120f2ad0ff426730b5e879d5990b5668639077b03c9c0f620fb607e783fde7c54120119ac8fff2c95169f10a2205120289814500edc0edf03c283c380f460f9e07d723ebc0fb404840243019b80ce009de2d4293f340fba86902ad281e610b0a57e21d938eca10fa886fc2ad783e990b64422e4bcca1b850dc88692034c81a900d31278a0948053c270281f750b10068e030b0634989df265619ac8fff2d33a2f3c0bd0067103bd03bdc1e4c079407db81fe913bc5a6b425202558abe81e7a9f9a07fe434815696c01c33591ffe5a3742f302f38186e061c030e83bbc0ef2079003c901f640ff289de2d2a21a3893ca84a4afd307fd4348156940f3ace0502c2968e87650986f1d9381bf00fea874d0872356bc176c8b8e03f9217400b64422e460f02b5d0ad8855402a25a39850fd71882ba2407057fd67bd1a2e068e0297014c00a640a660ae02614c1bcc86f4437b21a480d2c0699035201ac00d2a06e306ab968851dbd66b20800d9f16cfa9686d095804ad132f5a062d0685e649aba5a1503cacf8a820021201a20e8451022903b3c770004780efb0400453f029fc0a80077103c401615cd1410010a7409562cfea29f80a820ee603f4b594c3cd567dd765086fc2bf3a219c1d9f441e0ef80795afc90450076701e000f1557f61ffe0eeeb3cf598604ef167a910ce0ecfacc70fff2ccc967941e3e07adb29f59e2422801e02b3ec1001b35859b02ce6212b0095a0efeb3a906b0435921a480d2c0de6037501614e6941620b39c0f66434815694a8501e5a0c2c58f9722f04006cdaa29f814fe054002a081e20080c040805df8178cb36e555f42c4166e40fd2851003cd212a1d75c19840c2d373e0d2050040fd34f8842c292794ae0ec9e30f2b04a4029e014e812ad66a60f0c07a403e84f8882002f0590df83b282cd0a12b0095a0efeb2c704006ccd229f814fe054003c40c8026dfc1622b83c10011ffe04090205020581d9c0ede07773663912ac0588b017598c43485977aaafa16148c8a861603be21442c02c10011ffe04ed053b029dc0a725974420481028102c0867076703b781ddcd976280d077c998881616c01565c108a0078003c54f88820023ffcb29459514256012b4095c0ed603d201eb5b2c40f6659889588c3cb41858722e86b04358a1ac90d240694034b016200d7006ea284b818e11e7e862302780d9983d043ffcb29c07e39f11566227c421f400b115a6a0800848047ff8205c08180451045383b3c0f0c0f1f64f281e5566223b271d94261bc0efa878e437e043916702498c45c701e31183c179942d9015b10dc285440349036b82c941610b2428450076701e001e1c078a03c901e527c55638013bc0fff2c87214440edc0edf03c281e8c1f3c0fae47d781f680fba868e030b12795866809560f310cd647ff96405179e05e8033881de81dee0fb703fd21ff90d1c58e4b01704006c7aa12b0095a07ae07b321a380c2ce45a0d6086b2434901a5a87ad638cb1e4d0d70ef958ed43f201fa50d1c32009bcd58eb43c8559d87ff925090f0c0f1f43caa1a38ae0e895693cb0867076783b9aacec1984b1ae8867076783b581dbe0ee603bc83bde7c5563390a220ede03c301e900fa007d907db8277e7c3d5fe50d20058a2c4d214e80a6a0510050f827780800d89b2c08162f508120816077781deac0141001aec65718453f029fc0a80054103c401f900f90879a42540e884734495c0035421aa50d240694034e036b80dd00da7044fa227908845764463f019d84cfe8afe063722b9c192cdb360f475c0609008cd66c1aa13b414ec588d42890144c0a2a07a307cf03ebc0fb55bda08008480466b36209095804ad025701da41dfc07ae03d856be8200361f1102c0eef03bd15b72322d61e50f100fcead35587642f281e42b4843359b0a8863a031e03c98b00acf2f2bf8161780f9ad86307bba13c00f8a888f04bf81488641ecc772ff50625021e028b812ce566909f3585619068325c0cd48ebe43b121be41bff5b121d3ed6681d4d0400424033e2108a20452045315c1d9e5e57f02bf6a1bf00e4a53ca03c1a13c00f04843c2b6c35b0818fc498c6b3705e650f0886e264a52e8690d280996032901b105074277809008cd66c10a14480a260514028a81db80f0a07a307cf03ebc0fb452456b4da25580e2686fc2ad75701aaafa129012ac10544389a1bf00ea21d5a5f4d356f418fc55ae2bfe96040b01685e50777d7188200212b0095a0769077f5770820021201b00a8451022903c9ab81560090ef457eb0f3d0400424033e2108680435aecd0400453f01504ac961e6a1ffe07f903fd03bb81e3e07ad07d701f8c13bf250a0e2686fc279d434e870f0dfd61a7412a2afa4185a27dc1620ab485e560a78f05a1fbe91537a5f05851d95c273829d0287c1f1ed7be430a018442f3286e1437121b8d0dc88692034a01a580d32069c0352035f81b6c06ec036201aa80d3004a824ef35f0da64808d603240634d806c13e61ffe05b84ea6022dc88368e7608008fff2117212a07aecbc28035821ac51acc8692034a034bc0dc20d7f06a701b70af5205b8445b811e1a65c13e211ad46060f30851004ab14a0c99c023d4263fbc73876795dee11743359179e0c76031e01de81dee0f2603ca15e403f75316099c0422e43fb35df416ce1e7a98b05784429c014e80bb010544388a1c4d0df206fc075f01d8db64508b9aefa079e425402d9c0fecc48999c10510a8cd05b6a511077d66608144099c08e820800d76f4256012b40ed20efe03d1958883cb410010900d7012bb22205808680435077781de80ed0988239cd576247935583820035c6114fc0a7f02a003b980f10078a03f201e690f9084a81cd12e884745006a84354a57000f6c8692034a0eabd0d480db603740369c183c067602ee233591ffe0ce7533fa18b00ba005d1063721f85187e571f437e037dc0e84074603a401d441d4e07600667a32dc0be0d7232b9422c78153e05b8023e222b9c4641f810b1a08b702d621199b2541005159c055c2afa8bfe838c8d8f532ca04a343f021198116ed92a19acd707430e018740f2005e1066f81e759e1e07cc69b6325f5119e0469046b01a710d2556b20800848067c42114408a453e40efb076e03c283e781f5e07da03cc23e3d0950520a20f885e65ebb55b9c0f6a84f003deafd61111e0d7646bba1a480d28069c037401b882f32498b113d06250c30235bd0d708692034a01b840d6206e90bcc8e4644cf45e650dc28692034e10d4862f826980878169c4278b59ec09c056c22b6710e0e117430782f32866a64a523af90ec48967037c837fc0f0886f803883af38297014c014cc1853113f541e03d0213c01e7e8625021e1425d71660d6f435c21ae90d240694034c81aa01bcc069d037481b482adf427e8422497d4bcaa1a710d3a852e029801a480d2806b80c3003dd909e007c444479286882a54638200229f814fe054002a081f90080c040805df8178dd52c33599f10d3ad030f01f11842204f00bcaa3dd90a60043c0c41a35bd0d708692034a01a440d50069d8415078a03c94f888200a12050ad2066a475f21d890df20dff037c01c40654a8454022abd0d821e01894145c09671e0fa55c836041be41bfe070d06ff3af3ab30a3b581dcd3e221a3c56096b10a23b8ac4c565a43e84f90ab240100109504f90453f01504a8a2bc16437e01d443ab4be9a464b0325c18fc3a7d03f0331683e4410010b08056802b4812a09f208a7e053f815000a820406020414319734490546ad301aa10e26c9a203f0a1a480df807e042d901a900da00dae1f4d2e90874aa047c464b8e890116e401a080084ac025682c3aa1441612a1441001ac1c84ac0256812b80f4807966ad2a25580b08544144cbb50780d6087a04349013c00d50156f2f6f4f8843e802efc0f3489569a530fff03d681f8cabf895c046f321bd10d240696035801a540dc617996d6544ff4bcca1b8d0d2c06aa0ab7bdb58467a42f84bb881fa7c822ef80bc455ca42c213efc92dc497d6ad2125dc0d38869d434901a500d220d37035681ad00d5806b82a6281f1509a054e42784a13c0abac07fe590081a3a71841a40ab96853a082a21c4d0df807511f4d27569ab7a36f8aa935583aabf55b3434801620ab7807f6699503f99ab5e86fc2ac18fa690c9c536d0f9b053a9e7555b95e0b33892ad35560c8c4086fc03a881d80641adbee0ffcb2010347016227184f0599c0c287c192efa6a1ffe0d9706d3036fc156c0ba715ff053a93b5051072d306e846eba1a480d3206910354034fdcae433590b084f88461b818700ffa868e030b1084431ac335912fe05220282a1b152fc68696030e018780d781392090084fa422c01168091290a96ab086a9866b22f3c0c740c76031e155e80ffcb201034750ed82880287c0f3c87cd425412fa40b10557167df06919ecc1559d0d38869d434901a500d5006c306bf9383a21441001113eb95c421d01aa5081c86940362441b866b345c90cc2546345e7817a00c740c76063b818f00ce2077a079302ef80bc40cde2a4081fb9a96084a805871534aaa3c3f99a6541fda84224fbf24e89265c92fa869c434ea1a791a7c8692034a01a581a5e0691069b81ab40d6806c306cb836fc0d5806b806d781a980d9404d02a72154a887e708ba080084806a8f15421088a088e020721225115e551f2a780fe6854b10968200212010a58551307f33106c0a46040e4244a10e8116ce576163c0400424023ffc88360523020721225115e364a5d53847caa7f953c01ffe0fe6699201419883608cf055b3d618200212010c6006320533b53c01fcc8506620d8233c081c8489421d02a58123e57d60800848047ff82c780a0cc41b046782358081c848942dc022bc23e410010c4a043c0baab431409b484b40828a14c00a58189802072fd0d18dc88ce04cb010990afc127aa640869c434ea34fd0d240694034c81a440d680d76035601ae01bae088f0317153010c4a54a60c6d040064a82267c10ee04e66199a14b00a5c04c00637a31b9081c899604578920d0ae412420f3cbfbc1cb4b5268a93e888f24bea1a710d240d76641f0625021e138bd0a5c05301ac8226584db41f159e94856924beb3ed2a47429980a5a156f6a4881f15a65a4f4a47bbae4b1952c223c0c5c4e2fa05907c5426813d29654a86f85c9601be41eee8ebe0baaa259c0cd48c970f9b056002c4951d80f3cd2830617108b947accce02935923e9e03412a098b0422e45b3816d8888687f647f333380734686fc03b0110646dec98ab25fb8f77a941933811eb42359ea7c1001a8825406429f029f814fe054002a081dc40f100f4f07cf01f90080c040805df8178c13bd5142161d431a0b103a405d96012a02ade879a435421aa50d24069403660369ca88418641f7d4f4a74cd040044ab812b0095a04ae03b483bf80f460f4e03d713c8d13be541f03d021620a850079667d82ca95725817b7479fa55bda12e95850d51048042540265d0d6086b2434901a580d50069e72d90588024023359111e062e2199a35d91aee86bd434901a500d32069c037401aa41bce06d40ab785700089c8c6e443b8188c15bc3822091309de294a950010ee4078903f34f88a9fe21da81dfe0f5f9f21530902c2d3f682002120108a204526c950400424034c8da7d88434021a83bbc8c8a844d4c64069c820021201a77084510229022980f2053df5b2521a910d2406e10bcccf1a83beae5a5a794078367d8302110ad206f85c9601be40f048ebe0b05a18940cd48a66052f831f8192e07845b74b7648447818b8a76e15c00c4102279089a852d021e14ef818de90ed0dd11799681d81b89133e069406bb84e6a9d6d39c86f321bd10d240696037401b8c2f3206365ca80189485b433599f0e861c030f01778111e42110bcaa14b809cc928646bba1a480d28069c034981aa6105433599f0e8c37030e018740c3c05e1066f81f119e1e538303ceb3e9572d2b2a542b481be1725806f907bb23af82eaa866a464b8259c3e654d4da6c407f564beb0844932e069c434f25e550d240696029701af80d8606a6046b14db0640484f20283216740b3c2bfe11ac497d67df948280d38869e434901a580d2206c30353532b82ce14d750df807511906b6f6838981d3492fac997034e21a481b2e0dbf1d2e147cc2c141fc9a65407f564beb08449f7e520a034e21a750d3c9795434901a500d2c0530034881b0c0d700d7f035314ced0df853290c300f768200217710ea23e9a4ead231f8196e05f0432681f319c1c364a44fba11a4d5641894087933ce9c1c11e20b654c6a6d6ec50742e80245ca63066da0b65278a1dce0f1603f6d317844fa2279209e043a043b81110854cf1a87b31278a0a433ef20800ca634bcca1b850dc686e4434901a580d32069c035501a602adf018a9e40267a0ac00586297514bb091420400424033c7d08a2045203c634be80efad2f911d0529682db4f0c8240b3380a4d648a55e032307811cc047016208245963f4853427c298e3877781e4249fc2c78a50652ae296b23bbc0f20079d4617108b916ce07f5667006850734686fc072701cb00e84074803b04bfba63c14b100efa0c2e211734a800f38bf130e17815540ac68400678c01518151c05e942072131280ec10010900d2b6422881148114c04040241030b8845cc5f345330570165d411e2185c422e6957b3380734686fc294c4bbea951c22ea95494aa11dde4645664110d4a670527d8617108b9a546079d03bec8f085b381fd40f1d3c461ffe059c02dd236d90db886920697912aa44141974192d1852185d08ba09008cd642890144c0a28051503b701e140f4a0f9f07d794914a50e1f4a975a10020b12526a693e34a0911dd3c420f3084a8292722d9ca49e3b0e7347040047d3349b80f3084a802db108b92eb086e1437221a480d32069c034c1775a93588f5098ff08ba99c1293698fe422e692f03e9947a885b6267001e6158823c064ef3129d07c7d494111dc04a805b381f51a49e39a34d0a01bf01c9c072c03a101d200ec1304691261e6299c01f52845c97584370a1b910d240699034e01a900d30faae0ac051f41fb401614a468079867a501ef57eb08d7646bba1a480d2806b0034981b882f325e8e11dc04a824b7107c493a23f58690505e64845c899e426722598a32a8cd747ff81670764e85b8458f1466c9732d2085ebb0130c641a8f8f42f4a3a7d0ea4851c0310855740df206fe0c5da38fc0e500e4f04378279c137e8cf709fb06b064e786b2a8fba3a7d0ea286f9037e01cc81cdc0ebe1b5ba19a90cd285a8056b28068192e0aa764d18f8f82ee327250df946fea3e3477615fe8445156d17994370a1b890dc88692034a01a640d380d6f06c7835dc0d3051e003cc212a014ce8c677d9532a566742e4b1fac508b9a3a8b2a55cb4a16109732b92c03dea5d2a63dc17711ffe07984254145fd0b0805690567925b893a241f11fac346550b3805b8458f1466c9732d1b9437e01d443ab48652065b817c10be23bf60bd304004240a1d948a0eb6b7429001228175e51a9463f0325c1f1e88b71f4fa13e90804947a0bb8866a434023af9189c06f9070b01d041d1c0e9f24ec816340be08cb70b5d065d0527875690df807300e7d450783ea216c81f4c8481446b12e6531a684c302f4a17c4a3020f8f43270147021c486fc038981cc01d2c512e6d7f3e9f5ed6bb0f9cd1a1bf00ea207601f4d2c834161c36fb03ea216c81f4c864e24d20f8f824023359a176d0c428872144c0edc078503d183e781f3e0faf03ed01f750d1c4f1c03e92277ca2ae39a3437e037dc0c2c32a503cc212a09c08634a0b080acf030b108b95a6ac334215e90e2435b407985952b03300df086fa46fba1bf50f7a86f906fb01bf00dfc07150394039781d1e0e4f03a1944adc45432b87aec866343582190c0d24449f435101b0c1b9e0c5620aea1569797412050914387f8e1f0fff02ce016e5163c058d2283adadd0a400baf029ea293c13ce51130497221bca23486928395069c03580494d089abb6904b3013f07c7c11f4117c05ae47c7a1949b22544180fd20f6603be01e540ffa07fe9f251799949d04004347143cd095807ae03d80277e87e41858203090fe39a50616080c21ac10d648692034b016201bcc06ea39a550ec45e781de81e4c09df1900816223fd543750bcc0eef03c8017780bc209df030b05585893e06e866f98dd78200210309e383c5a13bc50d8429f01dc80f133e22a035435a0c2d19160800848068652103008a408a602c401858791886e843490379a314c1620a18c417163401ace85dfbb2c828ccf1b84ab81da81dfe07a507a783d7c0f640f6744ef4f91a8582255c0ed40eff03d283d3c1ebe07b207b3a1a3813bd3c8a0800d077420681da41dfc07a307a701eb80f6004050407817800bc80f66678e01a387655425a089c8c6e4447015f40c580489457721724673c10f20a84277ca10684a826d82e45d0d6086b1435921a480d28069603540365c1b4c0d96036881a780d9206eaa10538200f2d0b6e02da01530156c05850240218e1113e8877056f0e628244d4164a0b809df283601fa40ef8079503fe81ff80fba4f891fbf068e2831341949e380ee708a9917fe11743f3830c64e311f7d505e4c3181e6974be3efa9e384f211e6f053e07dfb3c703f541580a00050262825214f80ee4078907cf81f980fd00f7e43f5213b80b10068ea08509df2820a1a38a08a86166ff149e543cd2c801c104eec67bc41fa40ef8079503fe81ff80fbb3e2219ac86b4435aa1ad91adc8692034a01a581a5e06e806bb81b8c0dea0c6e671693fb8354a35590d280d2f06bb835b8875540700fd2077c03ca81ff40ffc07dd07c7213ba7c452f0426741a38a03286169abb09df2809214f80f120f9f03f301fa27f3c1001a00649e5453f029fc0a80054103c401f901f9c0406020402efc0bc632009b8f0f9e07d781f6a7fdd3fd90edc0f9e07cf93f343eec12a09318bea24d67244986c7c10010900cfef4206024380f124fcd0f2b4fe3429f01dc80fcc07e803f521a389fc889df02c4012a24bcd3ec079b53f7d0bcc0eef27e687fd8200212019f664fb927e8220580868043503b421df113be05882322a739999026b3a9f980f3e43cd01a3a4f2c277c09500b0e020033e1d14fc0a7f02a001504080c040805df8178dd2041aa10d24069c92fb04804354057e1b6b42f3c0ef407fe43470c8064c64491034e423b87040b2019f434fa142f302f381dde079007af81f981fee4fa503fea1859c1053d280fda858604ef493f82ee2335d9f2e85ee05ef018f40c7c0ef6079381ec678f53e3d12ae076a077f83d3c13bf3e420c2d0d3e161d3e1e9f0a853e03b901e241e9c09df9f1105899e23058821a7b1a00bccd3ddc7040bb2a02c28c80013bc1799430b01b850dc686e443be01e5633ec55be4b4412059e944f2327a893d700b104f6766700f01963f48470029a024593ce2871142d51dbba7b103b9c1e2c09df27a64a4e84ef131e09e200c2e211728e824784100114fc0a7f03b881e20080c0bbf0c3183ef913be4c808cbf048142450b105552c8584263c05f9a6404120572d2b686279793d110914abb60902cf2d679c823fd11fccf37446f024590e2686fc064b3e9a8386b3896442c100508c2081f437c2e4b00df2070d16fc08fe92b58c836452d141d0df80df7070f01d44869c88ff447f2c83493ae76569e0e1ea20c2d13fe22a6e0822d3a5702185d31b61f9e067592cf05609dd9043e310706a45bf945ee8370a1b8d0d240696037401bd02b80f23213bf23c20b83228e14cc156f4b4c97958477073052eef39121eec0f770bd304004256012b412bc07ae03d8030b813bc4efa4ae0237990d2406b0722f05861c8ba1ac10d648692034b037980dd40c6f431c233590c460ce743433685820023ffc0cc2068e030a93b3512ae04ac025681da41dac078003d183d380f5807ad43d701ec00f624ed544ab01e590b13393a9da2079645b781619c88423b813bc0586272699b4866b23ffc9d5a8639031d031d80ce4077a077b83c980f2807b203f401fe00ff4ceb903cf2255813be05899c950b6f1348a37790de086f2434901a580d320691034f0353c0b13277a19ac8fff274e233981dde077903c903d7c0fcc0fef07fb81fe59d3e498a0f3b095604ef8162671fd26289d224e94274ba1dda306c3ffc9d1c0eee9d110fff03eb13a387d743ffc1e3c0f1f672933a1d12ac076803be81e6013bf279a9cf88770078781e980fa207dc03ccb394c9cfa4e581f4f09de93d909de273b81da00efa07988a154e722737a11401d9c0f0e8a150867076783b7e2855395c9cb24e6a43c483e7e285539750f0a07a503ec02c3c9cc4422e6451a66285af8170416fc0fa64c9207d4a28523bfc785a4e40708f05868c8b05b579cb0ef6079383ed80b0d254616bef3961e2c0ee703e90277a27fc2dbdc7b42d7c4cce85b591414e350331237790de08692034b488f82002120108a204527c790b5f93e505e605e701fb592668615204da2c7816be0b6f2450079d85af82dbc4ccac8a30f3d0b6f74ad406d4d23043c0312cceb83168403d18dc860102f905e9866b236d9781836de39cec8362d2ec8369c2e05b41f1b0f738799206664332ae549194e0655035821a48d1d446610b6806a84349037780ccc8665465381954d09410010900845a022c01039091284c20c33213d44cbc14ea4ee4363d0d9286ca434901a581a5e06910359034f8161cbd0616dc3dce1e64810017ae43c8a26f7040e834901a640d2206a8069fc3279ee122538094a11985e3881aa12404069222c1040047ff814f814fc0a7f02a0015040ee20ee603c401e281e9e07d003f101f8d0fca0fcf020301020177e05e326e7a12926dfd371c1f7c986302b1a1b310d9a86ce632c0d9fa6df22d7c1a3e4dc142c20ea35d57c2c38751aebae161ceabe9b6e8a77029c81614752c156f02c2ba40a6b3a12a09b608ece03c001e287992f8760800cd80453f029fc0a80077105df9361c9b28cda4033322c3897dc37790de086f1437921a480d2c0d2f034c81aa00d920d6606a79361414ce88f7428084ce82402335919ce8de6437b21a480d3206a406ef0355c0ccc88f74980122e866b219b26c0c1201250488f74246922e85873b0ca6b90f2cc9ae804005ee70f324845cb202611613408342e4cf61faf07a842c4b910a6b79357499e908ba16fe05bd26ae8100199fe84ac03d52f2ec7ab5357912ae076a03c083d3c1e5ccd0221172170c3d4d3571161d19169a0644ff429f01e28177e079a66882170c9a5807c8669b335140ccc8dde437821a480d2c0de60375014903e2a8a2f02c439b28240219500a48066546ef27c550d240a2f027a01aa00d860def1b22a1225126c87b219accd2842968297c2ade9f1506aba19990d32064174990a1e068f8e0810b0aecb29a4a86412687866682402335919ce8de6437b21a480d3206b006c7837781aae066543333344c091285230533a27b880c428bc14ce8502099d186361990cd646ef2377d0de08692034a01a580d500de606f701b242adf188a9a0210020b130216095804ad3369040061172f7387992320245bf816f4845807f042350f84820742c39c884297c2ade86a846ab21a481a5e0d6f06b71ac98447818b8877431ba09008cd6428901455f65c100509028460045f122d8200212010cc24c8342060114008a20452045302438121e078603c803c9808080482078b22778185c422e66570ae550df80df7070f039380e580e6703a101d200ec1330291461df69962077d6451929900b1a4c7a2659117cd6c68052e0ae02634d0de884c335bf3cf495d545ef5b252dfc83524120519ae8e9f43a821d450ea48ea6437c837d80df806fe06ff81c340e640e77039f03af80ec60e8f038981ce80e860dfe263a816340f1885b603beb31e84ad689165e7a014806c7a8baf11ba131bd18fc0cf7064b92b8c0f08b7640f052b9698d117584893069c84ef4c7e861707d2861703ef80fdb250612fef4169418047011fd48a11dcf06bc434b06c582ee26595192c3b1b5b7ca17e00cd4a26b98d93f13913305dc462f817c1354018661bee0703070f039380e580e6703a101d180e90075103b002778989ab6ce98b308b76d974c57461707ee8bf2030b81dce07d20bcca62080dc686e4434b01a6633cd19140802848142ee330d908a80455022b03c380f14079203ca03c5d7a1a077e661c01e356decc68a02f8232de481c16d878c8e0fa0800cb661d4d12fec96be0cd665a1908b99838863a063b018f00ce407ee43cf313f10b6c04a807f33110d6decc4f425ed062ac0f9ac4241eef46314240233598bfecbfa4298029980a28079842db03e99977c8401432e8d95d7ab6c4f4033422ffc11ce07bd463f01938103e8f8f42080623179c6069202f4afa040dca096e70b307d997054b4321173189a2ffd10900f9acbda25f482679099cbbea4348a1a480d480d7e0374018e1187f1106080086b04358a35990d240694069781a440d5006c306bf8353823304428620db6cf82970299897983bea435821ac51acc8692034a034bc0d5006c306bf8353a5e141a450d268695434901a500d2c06a406bf01b100d5417d2885106b043490379a5cd4100109008cd665cdb01f4973e85120289814500cdc07d243cc216d81f4cb6f6621203e3d78503d76435821ac50d2406940361835fc0dda4895422d023bc081c84c20a0944aa0ae00ded48970daca97332e222b80ded609008cd64289014540f6a862524e592e380bd29801425abcb18370a1b910d240699035801a61bb0512a880fa15c01bda8dd80897e3dbe0bcc07ed43ceb2239845c85b6037421ba90fe48692034b0dbd90d2206b204cf2133996de4b681bb00f768200af56d11ce44f4040fa1f11082044e60800c424874b0cd6447712d850bcc0ce6927d040065ac229f814fe0f9e07e701018177e465f1f7d040165a0823f911fe8472040fa1078106c0c5f25a18a6003b2a8711438a21be40dfc0e77073b02c590b9a3cf02e87051107dbc193a57923edc8f224a641e7a0163494183d5003e2b2c5831840f77427801771147e4b1945cf12cb40cd2b6f70cd5040142ee2335d18be0b16439f239f90df20df6039001d9046e805f04871232dc0c120cf712bb21064105e26fe09028916654a49d78240a1734961c091664ebb29f095288a3f8f2f040142ee329a40a40479742780313c08804afa02f8232dc0cd2860902d72213c08fa469e603da106495e838be0bb8864a11ba219a90ecc8bf6037f01c844dfd18c591463cf402c69283095d6851183274a6402002120194f6845204530243c95bc1e3218be0b1642b689c680b9c2bda19aeb6fb433b129f00f08cad0451f819f40f04866844b381948133c9259852704014240a177118be1c2f254a02459173c4ab9058b215140e7c8e7e42b1a1be41bec0554038b01d9046e805f0465b928642d7412050bb8caa842f5017e046e89cee43b1a1d910ecc86f906fb01bf80e72074c039e9299c2ed4177119ae85f04871232dc0c120c7e067b816b96ec8047d03c1301f9088007154717a1be40dfc0739039e97438200a177119ae8c5f0388a1c510df206fe073b81cf80ec60e76058b2173446e805f04871232dc0c120cf702d725d0d109e082f8d3d4a760bb905dc60c9adbed94e80f8f464b8147a210cf5d9785036ef035821ac90d240696037081a7835a88a667d9508be028ec7d38ba1a16a80922f43611ccf56e1e2d18c619acc9f524fca1a40949a4a53652c233980fda85898e35048065282243c1e2c85868e2723a0252828f103f6d29280fa40b0e8327462063c89291651e4162491464a3e651eb188111cc06fc072701cb00e84074803b03d5ba51e08f520c9c10050bb88c5f2310268500df8070a070f039380e54074203a401d440eac076004f38163494184a154290128591d2e874c437c837d80e2c07641b7da2e7846e806194871232dc0c12461f52bb211f4105e24ba173c2ede09028cd7448b2dbed0e2286f9074b82edd19ff281a080285d402380f4350b5884187aa3040142ee2335d176e8bb6433e043890cd08bf602d5013f47a1a841808cb49ee03ca83f7d0fbb279a0cc249ee24f5a3c590b1248a302da878c83f6a99090b13228e93d207d284970589245189989de4416260c9c1858866d08ba0d20ee02080084a819012dbc023e4277c0950faae765086fc782d49d720a90401442784748388a1c4d0df206fc075f01d45b7dc36d91b6e8692034b01a440d3cfb2a18ac04c33015048142ee21cc00eca45075b5badbed09140a3e05d783af91d7e8761429ea1be41bec06fe0527838580e820e8e073301ce00b1a49ad455b817c1763c8032080285dc456b299dc0be08aa7465b8207808e816ba7850ff020820fa7e080284aa082a217600e2292ae495421be40c9c04180384046486d3325b06d3c1a700d6006e8044f2227d099c8c6f5de3a1811df45105611742998d6a41856310c30b845c7223a0e2286f9074b91d102eccf9cc7b4885664349049ac0d2302fe113e889e443b810e9dd3d25dc359cfcba0dc286e3437221a480d2c0699034e01aa80d30e5721aec8d77434901a500d3806937d9506167e5d058804ef0120592a40ffe4348019a11d7c876043b121be40df80dff038881cc00e9a0710047f276008c06848a3c0f061682e348ef1fbd0480435401ad01aec048944cfc0688370a1b8d0d24069606b781ad809a105420ac123b68326c6692f33492f4617122390dd086ea46eba1a480d2c0699034881aa00d640d3f8a3707fd532101a380c2a85e619acc8f0463b018f00ff048a3249301ff94ccb1a420bb88c5f0348030b880f2a3d652b59229591f43c06447f21c350e1c8e1e438821be41bec06fc06ff81c440e30073403a083a380ec80e7f03b101634162cc90242900173846e805f04304018242d741205122c9dd942ea014a4324c0cb7055f05ac8233115950a5c0a66028321b110d8a8694034b01a4e032d19aa0c9c18e41fef226a91ce8639079383f3c1fee175e0f8d0400646ea29f814fe07e407e701ef9185c186443171beda468b234c91a48f1e03c803c980f2ac8a3030a8643211741a424664347e45c43ffc0ff207fa078f85d783e1c100109008fff245c2114408a408a6045383c781e3e87900793010100904078346170d695225c1055453345e2a456922d40f8b226a185c0fff2454044c50ff4c0796221a299a2ffc33590bca0c37030e05d8c3e243fbc0ff011310f85256b1b5f36fb858f12281185d19169130851103c301e900fb20fb706174193a3134509a343921701a3f224e6b5c06485729486c2440a1440911ad9a60d2314c6776c335a0adc46fe062f823f911fe88bf023088ebe301c1c411bfe07626df306e178e5487b43c801ff50d1c061522dec22e8617108b990dc487122ffa1a300d1a068e053301e5608fc3c980ffc868e8b7b07dd434745ff8200212b0095a07a303d701ec019ac8c2e0266a1ac10d648692034b037980dd415c06fef473142ce11e44185c056e066b32069143c483524242179419cc079002ef017840ffa87cc434711294893eefaa19acc7fe02002120190788451022902298121e079543c221a3a2f351f6509008cd642890144c0a2846320fbb04004256012b412bc0efe03d181eb80f60080f02f211cf5722e87a2573601ac10d6286b2434901a500d2c06a806f3035fc1bdc06c90cbb91894ccec100119acc7cc6406212b01dfc07a303d701ec0101e05e4239ea40615cd8e39e19acc80042f2830dc0c380ce603c8017780bc207fd431b21a3a31e433598fee8672079301ff90d1c269146ef31e66036c10010900c7e2422882298121e040403caa1a38781e47eb23eb07849b0f917653b7445c70331a31bd0c8206e848f2b7408240233598fb285120289814500fba868e23eb45739c1c11a2d0d1d142608c4051c237e810051c3c047e4427823988d3c8419201b2d3523d091eb019acc7bd431d031d81e4c07fe47bba1a387e86866342968297cf8ac10018d16868e20b8a10100f04b70b0b05a18946f9045d9452f818e1099cac7e437421305b68c1001095804ae077f01ec0101e05e4079fab9b02f6e8a5f339f0cd645e7030dc0c380ce603c803dd9775e18da0d2406a82adf0cd6431d033590c7807cd5bb20f778348014408ec48b9623c0b1e110df80713071701d948c40bb1b42bcc62f83a301d808e88dbda0bb48e9743a621d350df20df6037e01c440e30074503b201d806decbcf00200a12050bb88c960e4ca43890cd0c6434d60014d00bf40b4f048b2128d7118884e0230c69e8200a12050bb8c6cf437e037dc0e8c07601b7b31d10172e0c9602ed243891d2e874c42fd01be41bec388c438881c600ec808bf02308765446e88916634f214d1b1c41771172e0c960871219a10bf405a60b31040047ff812b0095a07ae03d8030b8099abc7346b3216e91a5e1b728e4e87ae03d803d598e5486900288471d87b32185416ccf1ce8e4a85108ce14721638f01f758c8f1a428e344715638e21a400add1c460ffcc6498d210cd6461b818700f200c2e815f47134348467682b711a3d8dc647098e190481438981d36318410058d50847d8d9504016380211f4109e469e420d065950df80746711946fc1e86a38790df91b3e08028c5f0230811888d3c8428042711bb514ac04a3438c21be40e7c0e97058b0bb68cb2a1bf01c9c072c03af01d8013cc4080064b089acd8d410050902c6ce4251012808d9e86fc070f039380e58075e03b0011f908c20462234f2279808500a17064b1b34862fb87c8200b1aec8d8e3d0d442791a79192d1a720e1a870e470f21be41bec06fc03a081d146702858e05d7832582cd412050bb888bf023081188122c87114389a1be40df80708039901d101d7c07421b7ca16386d8485fa0aa504816351024590e2286f9074b996482e6022fc0bb49b0508fd04015e2984318200a1205105e041a1b1fa1bf00e260e2e19c0a6595122c8baf56010615845d468b430a8e33d8c971a0a0f2b1a0a0bb8864c152a8b36861b01e441ebc07d803fe4677a0b8a5d610dc286e3437221a480d2c0699034e01aa80d30f066185d05c68ce087d907db81f550fbc86158c99115321173191c8c964649232441938bac21b850dc68692034b01a700d54156f044f25c98088aed120ac6c642436621b350d9c8d9f434681a480d280696034c81aa01abe0d7f034f01b240dd40d670ab7ba9385b33ce583c722d983cacc3703ff4c3683fec1f7516cc1f521dde077a70313b1021c50400453f029fc1f3c07e41d288fbe83742375d893e0692034c81339133c86910354034fe287c1a3a2bb41f4a0c9c555c2ed41205172e196542ea024590a40f40e0cec37405b141044a03e95c0866b214b40a483c3319cf0b6f7a5f07138c1d05dc462f81d080e90075603b0019a50bf206194304886bc2d7419a11d7c8760437c81bf00e22074d78ab058604ef36de8240a1d810ec49b37437e037fc0e9a0710361704014240a1be00e22d2e60800848062dea114408a408a6048781e401e4c0404024103c590b1245ef03bea347e2f64d9290d489b860d4d08ee22f121440143c079543c22d87c701c44b94edd1cfc9b1a117653b740c5602ab031bd0dd0869206e79ccc866b217a5893e06e14371a26790d24069606af035f80dd006f4031c2dd0119dc0679031206a9c25d41810099c86b0435921a480d2c06e106f301ba8700a18e209008cd6627e115950a240513028a014541f5e07da0243019c00fa48798468f915d80b1245aa628745959c1021f754cc48b6603ea2752461b08e1e437e039fc0e9a3381462f904d1162c84f005cb01ed50bb4b70b02e837968330907290d24069c035801b301b6c06e80267226796d6486384637a18100dc48694035181b100ddc457d032d0d985155c046e0a0d040042aa8158d082c040e421082b98226c1440143c07dd47c7af0a07aecb6ef035821a480d8605890637b159c893e864377e91dba03020505866b314650c740c7602f101fb90f3c8d1f02c3010018a9e8510050f01ff90f9a866346ef21bc50d240d2f034883599e945149d0800c52f2298a1a580d6406ce037181339133cc53b629f81fd90aaa0563420b3241a29e213c06ec03dde588314d6080087c5489ca429c111e0412089b3760026103ddd8a188eb20d54156f80cb04804348a1a550d240696034e01aa82adee5b20ffc866346ef21bc10de28692034b034bc0d2206a8034f03598099cc50f133d45086285217780bc21561624f81ba10d2406a802c322dd8ab7c0368348acd65df4414706cdcda9a0b0cdb7a6db8f2320fdb13fe09028713038f01c900e60074d03ad0b2cc48b42c38825e40a68321449889f505856dbd0480466b313b50a240513227987d28527bd4d82c4812a014ce8d8f4364b09e43654161489a807ed22718efa08972b6b0435921a580dd4f2320bba44df0637a7091b6e41810099c86b0435921a480d2c06a8037081ba82330197b6e4f0400466b312fd186e061d02ef017842ac2c49f037421ba5133c84ce434901a500d2206d1026101039151c04120aed37b504cf2133989643be8225b817a57b021b86080085f405f7025bc2f74e94e0800860403030131038481bed02b1a105820741a4538489849434901810aa841a450d2406b00374013392ac2edaa0d6086b2434901a580dc206ea0ab085e9866b231d80c78067205df01fb916de05b603ff23f990d20058902541110d88f88a1f03e6b12147f7d01960d228693434901a500d3806c4044fb106c10ee8c3a7e860f774278027fc88d286914349a1a480d28069c06af01ac00d88089f44cf3106c10ee043a118704ba8200301950d2c06a6035901b38133caf415df5025980d38869d469fa624d0f9a8692034a01a64082c04140327014706d6a86a803688375c0ac68478437e031bd0af808cf038981c780e48074d03ad0e924828c1f15214e415608008480620c21bf01c9c072a03b00dbd98832442404f381f350984441f020721a4d0d2a8694034b01b100d5411982214223bc08b090c208f084fa4467828bc828c17710c9c051c087122fd9b5ac2598096c07cd43271dc58261011a45074293db9cc1c4c0eca3b1b6d6f0cd642b010cd88768863a063b031dc0c780672079302ef80ffc86901fb40161413bc04806108818e118de8625031703ddd0f8a84f021e8212a087e68691434aa1a480d2c069c0355396c820023ffc7d94bd981feb81a710d3a869e4267226790d240694034b01aa01abe0daf06db90f500b70c3d80207210580828047842caa233c0b9041460800840202118ec7025d41001312688d6020a047883cf21440588243c946db21a480d230f221fff0e3e1ffe06a80361908290d3a869e434a01a581afe0db71e9d22dd90df8059c711506e846eba1a480d3206a8069fa884866b30e91186e061c067301e400b0a0634437421ba90d240696035401ac813bc8b7672801f3209008cd647ff90e1d0a24051503c281f750d203f6802c28277886682c7e03cc21ed50a2040cc03dea13c087120b7745bb22c780b38388a437e434e86db26b606dbc277c86a243505fb410de9095005850c41106410800848042288114a142c100109008fff21aa2161082e284510229022980904077d5e462a9640a2006e84374a2ddd16ecb634034901a50163c059c03708373c1bcc0dee21a7217a56e8086fc02ad031587afe071303c22e8690ca473326fe8058503bebf66834801e540b1105c6080285dc46fb838781cce0736073781d447d349d5a447fa23f9641a433c040fa10b415ac85fe154f040142ee22078083c0ad643068abf83308277a199412a20cf4223e0a8c335986448ce603c8055850dd086ea434901a580d5006b28647156f026722679161d00da0b0a8b7608008480466b30add0b0842d5422881148114c08a7048783c98080804821e462f03c54b206e84374a1ba90d240694034b01ad00db206e106f301b981bdc06a6035910bb00f188b6e03bea347c85e4363402f4add010cd80623032002e3c0cc68cf6430284900266428780f08bc2c5ebf8d91112dc9af2163c04ce44cf2d9280efa8d1f07ff823b80b72c2d71bf9ad8d00bd2b6ff0edd0d90409a007834920013c058fc1e0a143c3c200f090cd66165219c84d228dde437821a480d2c0691035401a7a10550af47790c0cc169aa1ef5833c84f0025401e611a3e3a5d450f103687c7c1a450d308692034c81ba00dc86b52851c88ee2136a2878855c05852157a1f6a06e4bd39de44100109008451022902298121e0f2603c230a7053a4878c42ce01910161c1b881b54219586c3ef002163c05881e0790a400f1c8cae0331a19047b0206c306f30d91482243ffc0b38baaa080084806140a114408a4090f079301df509500478435221a990b0a6e1a84e2879842540fa891b1e86c94365216140d240696069781a440d640d3e0267300d84cf5092d4d22879e4254424ca1251092484b48711438921be41bec070d07370385c0e6a08ff447f2347c7ac83bd9212923e990b621f5209028d1f1eb2109491f4c85b103ea27315e034f6194d228dde434901aa02ade0b0e80db0b0e77910d1f81430481611d909011c3c904a437e0347c7ac8363553a508ff447f2765453a48d1f7ac90711438921be41bec070d07370385c0e6a08ff447f2347c7ac83bd953a50d1f844f42280efb04005e45010397bd4f71a0950f8ee7f4288ee203c81614843c421a477f81e941ebf086e0f120f9f03f30277e0b8c33598264c209461b8187019cc079004ef818d90dd08dd7434901a640d2206a8069f855bdf654277878e6414f024023359815085120289814540fa4858a20e9a1a3814cc07dd4288107c483e484e003170f4157eb091b672a141ed0f7b06e14c1da1a48088a670e83d297555c8ca12d5badc1ed509e0392c19528b10483aa8691434901a700d60089f4267210e809863e9f02f4a3e3d0be241591b54baf39f653071c34f46b6858fc07b5606601ef509e041c6434901a440dc21ad4437521a59b6bc1a700d6006d0037401339133c8c6f431c2259818ac0c3f1df4013080800840e50e68104008740f8f4226a28780a38057d1b8722e38834e382043eeaca950ccc8c7e2ce9392c19528b104362a415904dfab8e1088286f90e094197434901a700dd0089e4d6a21114c1dc1a440dc23eca494e1ad4a0be904bc7e300400444f21114111c3b4420c021a480dd00c6f4da2a31580dec85e9434c8e10c1aaf05ca0800869103544172820021a3414cc15c0504f037990dec8692034c81a701aaf018a7c2a103a707041674533057011bcc86f6434901a640d380d5772b90cd65f97255bd0d508d575b5601a480d3206e8037b1b1b8261814110a0a865908dd04814386a38790df206fc038881cc07a88245a0c5c13960c4a136608008480422881148114c08a7048781010385e39811c070f2310dd086ea434901a580dc206b2209d214407afa1e568148b59102f4ad270099cb7d40f2b07bd4911bf5884ef103e181f904aa0d388d3f434901a641baefada0900c1274487bceea08e21a300d1a068e05331047d0fbabb807d530cd64c410edfc673d0400822eb9681de1302d83e950438779040a51deb103f90f788f8e5952a13c1eb5c1f75820807d25952a37dd5a6a86fc20660e68d09e01ef66e123f351bd98f36a07141440143d0382707c3bc81fbf0cd6461b8187019cd02c219acc0d742880287881dc8c37030e033980f2022e30c6d40ea434701f740f2b020a0800848060702114408a408a604538243de73417a53b74199681ba07dd1c3bc0a89de423e3d78503bea435826b60359502d50f0a0faf1f54adfd06fe687dd569aa13c00d1c07bd5eb4818e118de8621083fa1b8579c68692021d01a700d60044d427104ce8200300f5081c86b246b3a1a580d32069e06cf99159b84bd0b866b3028881528c37030e01e400c6c86e846eba1a480d320691783740a41cc08fcb9778055be7780ef620800c0890901409b81190481437c263e5257e86f902502845866b230dc0c380790031b21ba10dd48dd7434901a580d3206a80367034fc3888159a080084805e862114408a408a60453bf5983471bb583c48ca9478b4570176cc1f3a11be0528142f044080f70de65b6386f482e7028f8497433590c740c76063b818f00ce40f2603d901fa0177c066d04efc06686ef21bc10d2406960348bd948317014942734feb202f410010d3c06aa044f21114081c97267c2b3ff403e6b0040161c040047ff900fd14cc156f44a781aa10d24069c06af01ac00da00dae036f01ba0133c86384637a189409748414020b010480b28044d42e5015f4e9f500cd7fae040044cf21339806c869e434b01b39b80c1001113ebbc4113d07ee5feb81001133c84ce44b30c90508008414020b010480968089f47bba1a750d3c851c034a01a581b5e06f002ca019901fcc87fe43270118813fc87284394a1be41bec06f803870ca9447fc1001090086914349a1a550d240694034b01a701abc06b006ef01b100d54099e4267219902ade07fe5fde0227d113c84120210812e976748499049b85068200212017fb88691434aa1a480d2c069c0358035f81bbc06aa0267219902ade07fe5fde0227d113c84211fee813e909188c3a145e8c3a7f7207fe5fde0ff5514ccff020d60bd960d653fc0452f855bd129e06a8434901a700d4006b006bf036b80dd0099e5db4813e90c7084b60226a117115ce0ae60b233eca434f21a580d64efaa0b0805891cb407ee8332237790de086f1434901a581a5e06a8034f035982ade3b690587089e8288028780ffc87cd4332237790de28692069781a441accefaa08008cd65fadafe090c740c76033903c980f3c89df02540f8d80cc807fe450f81f3578ea3f8b1df5210391acc95b57bb10691434aa5f710d240696046781a900d543d0e20a309de02c2833597ef68c37030e01e41f9fc100109008cd65fb4a144c0a28078503cc212a07d683ea2450f83e3d78503c750207211a40984634e7ec6fd9a7648858a7ec93bc00ab7bba5992a320d82002120108a2045204530101065d8357c3a713e9c42c23f55820235a583dea5d28111e139a13bc040042402fd2108a20452048781e401e4c077d5976023d9700e1a9a19acbf421f9ca19c87c6e1e7a7b24563a19ac8c37030e01e750c6c84a8037421a480d22fb1a7e428f9f079b212a1f5441a450d308692034c81b300dd006e43f530cd65c1c0fc8d0d24069c03740e5710c708d575b560188c8e7c1aa01bccf69e7e3a87a50797212a1f604fc2c0f303f131f8ba299877a655be19acba211f6525701ed2c1a450d2a86984e1221a480d2c069903741c3182540fad07d6abf061f54bea88240233597d808513028a0145409083ef903dea5d28111e089e4bab04e68240afb3d0d228d2e434c21a481a5e0699034e01a800d4806d603720227d113c88f7423e221bc0878043a022101198115c07b542780f9490df80713071701c640e6032321e1401f510b180f8f422eaf5810a383240429482e3894dcfb290d3c869603533ec98c4207b59c4b0400847ba11f17c4efa1e0dd48dd7434b01a640d4c0d3f7d5704805ed221a480d500de60ae00fad91bae92f4034cab069de50c6f9f513ea886c7a1b250d948692034b034bc0d2206a6069f023dd7d0e11f272281f4a7b488692034881aa01bcc15c07b4f0480466b2144cc69410017850189330c53d8d1f4c3e4183a881d819c14120119ac85120289814500a2a078507cf83ebc0fb4079844ef812a07d0607dd43470ef80533c1001113e889e420894689f360f1cc3e9419a139dc8c7e05ff817a517dc0a8f04cf23e990d62864e034a03e3d1afe13e60d988d9e46cfa1a481a5e06990348bd0285870f9490df8071303a6843917346bc5505c701f517cba86e14c1da1a4808d467167caa07bd427801ed52bf4975545f70dd6dc8ccf5a40c5c39507a0b075103b007569641a066a43290177164643d4f43ea211a46dec0cb707d3217c1643a064d1f1f3e3a43c481e401e4c09df79dd058971293dce08f53e2643cf2277c0950f8ba1bbc86f1437921a481a5e0699034883599debc16207b488692034881aa07b30395c4bddb952866b2f879186e061c03cea277c7a4e0b0e0c6d09df7c3305881c498ea582e92f0660b0a18821de00e0e1e0cc120109128b0e209b0400424021a382a9e3dce1e25811f111ee84140208822bc7bb28692035401ad00dc204894268012640898869d434f234f91a7e8694034b034bc0d3206b806c701bb40de006ca06eb819990cca9a9d4d0d828dd349a4956080086e14371a1b9179048692034b01a640d3806a4035501a6011ee840e4240223387b641226161cf69208008480423e223dd084004231e38a133909183db40d6506a446a7a6a6c0d240699037901999352868ea7b848d4f4d4d81a65e50c120108f888f7422c82338091286a8434903778251e066542f4a18088cac2c39dd1c1a580d3c1132080084804246022bc28d011320d488d4e4349034bc0d220d6654cb0cd65cae2e008ba4c10010900869c03520227d113c847c447ba123008220420024c90a9835221a990d240696035401a79cae41ba11bae8692034c834fdd9843bfc0f4a0f5f03d903cb913be04a87b0b0588779105881c1c0ef003104e5720d2406e879190623028c1df69e462161435b406e84332a19990d24f44e099c899e42610130d0e6c1b850dc68692034b01a900d6006aa78310df7437e39a3837421ba90d2406960348bc1d99c0a1bf01beed90e174e160e0902853d4290024590ba8128e0bb8865d1b2ba19a10cd2860911b7a16b913cc864e0b1b0429103f05227a8b08f75c7b8506832e8f41db2bc17100b8005be03cf21fd9795e3f9a12fe5ff20a383094429ea783c0a503d115b5681c3563fe86f90eb90e1e047fa23f9115c04660283214840a5804fa03e6a1471b3cc33597a308c37030e03bbc0f2009de7a453d12133d06e8437521a480d2c0691791f040042c3018d90dd086ea434901a580d2206b20367308287ff8f3941ddc0f1f07d73d0c832b34109ca004ce8240a23f95882f22e08b011f20a2011fa13bcf4026f6605e9462b01558884c19a1131cdcb6099c97d024f908bf125d0d4e06b3b9529e72257011bcc86f4434901a580d9806950371816180acab8413825040142ee2106854ac2a9a2174111721c5040042402114408a408a6045381e441e4e040468af3c4c79410586707d04004370a1b910d240699035801a6089b41e550b881df608008dde4378af3400d240d2f020721b841acc0d9e78f90dde4378a1a481a5e06e106b30f2602f4cf3180d30920b2f310691434c21a480d3206e806ef01b900cca86664d0d82f988ed41201722e9a7843582359908b20692069797929c0c21618773c1ae1331e267a0800bc6a1e530103908d4055802d121b65793e1b6a116c054802ca2db2d24e036ba0de444fe161ee33e0d240694035201aa5e0bcf25978c83c971fad04c4099d3c4f0fe105851c1c0c4bd0dd086ea434901a580d5006a603593c1882c2b12f849f8916845b04a08790406664321019000bd29abc24dd06e14371a1a480d2c06a40355126c820025574133c84ce42f4a10580c0c159208b404b634f10b0f72150d666d65040042402108c119c04ce4244a5c9c35841a450d2a8692034b01a900d54f05e080084804533057011bcc86f4437b21a480d2c0699035201a541aae047c5e2888f78240a16f8d234207d20341c0a116c045923e7058602aa870bc2b2c1619c0c4335978763b390333268280c820ce74d5521bd10dec8692034b01a640d48069506abb89286ef21bc933948692034c812940d220d4f359104804320814600c460cf642e49dc485878f168d0fa130c0bd286214c890691434c21a480d3206b0037202679099c896e36810a2e04b389f7837081ac8bd1c1aa01a7e156f72b9119872a51198643d0481466ba1c4c0e9a105442e2817182ecc33591bbc86f0434901a580dc20de603750e094637c23f90e1a8e1e437c81bf00e22d8de4d7885e9428c01b8532f06a9e143c0f8f43220efd10cac04c30bf185059df40efa90d6086b1434901a500dc20d7f02f4a25b827cc133909848e8e0d228698434901a640d6006e80372060f44cf4363d0d928692034b01a440d4c06b272a52f420803156f76ef0d4f72a5112e08600ed68c9441aa10d548d57434901a580d3206e8037181bd8da341b841bcc6d160d1cef0a080090184267210480842103a7780156f774706a843552355d0d240696034c81ac00dd006e3037b3bb5861b980e8ae0031bd0c70987330bf06aa5dd410c083742375d0d2406990354034fc2adeecc222ac6b3a111c044521533b824346810013104089f444f2edfc111c04451da205e6477228c560da2a17a5309206ea420721a580d64557608008c6f4e1201ba9081c8696020912b682402335918de8638426a826b809ac19e114cf18821dbfbb6b8288396886f321bd10d240696035801a540dc617995e8337d1044fa227976e217991b85b72c8371a1b910d2c0699035501a61daf45701da94130cc24c1001099c842147470de6437a21a480d2c06b0034a81b8c2f32a99608008480443b010e4c4a41201209e04441da205e642f5212eb482684898200212016fa2089f444f22238088a3b440bcc88278081c904d02090617c244c1001090086e3437221a580d3206aa034c01225209a103a087261620dc286e3437221a480d2c0699035201aa80d30e24a113e889e443b010e4c4c4ec5c2004eca50c2c3d9a64005e661cdec99a0902986f19a7326682c50c95064a4ba90037e039bdd79417711d3ec812116e11e2090285d4048b23258d60429f814fe054002a081018081005e3754d05510b31045a08f106fc0381ba9a82402335974483af95b49a18b018de86e846eb2375d0d240d2f034c836980d940d3f057fa227d1a1c612e19ac8ce746f321a480d3810d0113f0a1e6cf9040142ee215b115ae854e054f0d0ac2f84e90174500539029a829b80f6cb9a25d57ae9e4744206a84354a30780f7c8692034a01a700d6006e806d38227d113c886f02210c801080285dc466b2317c143e06760673a99fd0d02062c02e8031b9176c8c3f074ba1d310e9a86f906fb01bf00e440758071b01c801cde09bf44b30265d12fc09d7462f217a8182e04be420c8ad79cd12e8840d508692034e01ba0113e8877736508d60b713a975d20255bd0d5086a9434901a500da00da71d2581ed909e0e99a08028866440f04329d3b3a8f8354267d50d2467b2113e889e5d45863899298df79d2022998129e3a652adf0480466b2223874a28489451b033b80c48048c02672299d133c8500027d04ba864b0dbe00fc085b20fc339674447867106d34e9010950156f43cd21aa10d528692034a01b401b4e3a4b03db2db39654ab2005c960e59c3df41aa11aae8692034c81ba00dece6ca0fd286151bf9b80f8240a3ffc0ba00ba742ed224bcaabc1855866411640b90164a185c129330c90cd64617061910d989abf37db06f619cf0625021e05768240a245c10ee091642baa14a4171cc28a0c460b8f0ae93a210ae00e86116be3a3342b0017080b7a1ad143f4ac8000fc299c273450fbe5c85215890c2a06ce43f4a1a580b7c05c4034f06c9cbc7c18940878089f495805768447022792d30e07a09008de6437b21a480d32069c06abb96c8eb307615b3e4e7700f34ba0819000b9b06cf639a243542355d0d24069906af01ac00dd00dde037b39af9cd121aa10d528d57434901a500d32069c03630363c1b5c06e806d381bd8113e974f0ae0021dc0f6c8cd65cb38e6c90f7c8c1e0278019d819cea67f4316034380ba205d006372299d0fc2b6b74573828dd0df807601b7b019a90fc08c7e6d9939a2435421aa51aae8692034a01a640d380d5e035801b300dd00dde06d381bd8113e98640ae0010f010ee0fbe43db2e6bd72ce07be42780e4b0654a39b2460f019d819ac8ce7533fa17440ba007e15b5ba95ac0df807601b7d1d5a866b218e16d264fee19acb20003f4a26790c708c6f425d2188c19ce99de4341027b8331c66b887dc120172d88480466b21a710d3a8d3e434901a501a5e0da606f301b440d9415c01cc50122510ee0575448f8172414ce8ce74687267f824023359111c381e42c02188c093a0574433d0a6782402345c0d1c05320533057011bcc86f4437b21a480d2c0699034e01a900d60069503718355c7240b95643c402279113e88772bf109560c0433808447818b82c0c1201143e051003e421e6908f888f7422c122e82e40490820021201113c889f421d021dcc4a4e5511e3cbd06729a8ecf5e8304ce5c8f099e8260818b8205017a6099c899e5c9e8e4fd728c851003cab6b182002cbb0723c0f3e450f83cbd096cc906727884505e8309567277393a19762f4182e18e4d8726a87915e830f275e83040042402dac508a2045204530229c1dfe0789696f06f846fba37f90df206fc06ff83af81d4c320d0eb3219a96df0e22a1e2c0fbe6d650400447ba11f108460414081d0625025a9c229b318400866b2e39c26643ffc0f460f9e1c678fae8200212b0095a0f664d0fa2778cd64100171f88a7e053f83e780acc86cc4349037982b8009de066b25551384a6fb60800b8e14256012b40f46e3c222321a921ecc868e04ef066b0266c1ac1340c1ac671d485320ae0237990d2406b0099b0cd644ef013350d6086b2434901a581bcc06ea6fef0fff1c6783c7c1f5c38d542a3015990d98869206f30570013bcd5e271a409de1c17383d834601a340a64e2c213bc040042402e2c508a0045102290243c1d9e0eff03c301e241e3c07910793810106b1c88ee04ab0e2dd1a2e068e03caa1441c304d5e0705c056542ab1cd982980561cae04e279c524100119ac8ce75c1c037990de88692034b01b300dc605665c3d05659b84817a537dc8d9f434c8359db3c415180acc86cc46cfa1a480d32069106b3b6b0844fa5dcc44f4277dac741885825423dd08f8840042402116008b447ce172e0c96166f0481438981c780e480730074b01d686d6eb87f048b214a4db54120509140a3e61490e7f058b33818547017a50ab2103a080089df1c1c0e1b4705c385842b321595151c0422081d0a660ae0237990dec8692034c81a700d980d57044fa159510ee043a21b7040042402114408a408a604538e13c3bec18845f7ce1112ade86a8435521a480d2c06cc037401b8cfd4ce11c0f2a85c41ac88d2dc6f449c3f0311b74083470decc6f56741a7000227a413c8620386f040042b32702c2b2cdecdc1b410010acc856542a302a39c11c70dd0c46e0d26f5637090bd30cd6434aa60b93848869603151c60866b21b310d9c9bed434901a580dc20de60375018e10c42e012155ce07e0b048ba619cf2c4163bd0556205b0cd646d30379819ce8ba60316058282002120108140816021a010d410dc048804ef37f09620b16a8361a1b110d240694037401b881bce6d1a0d2c06ea625f0cd642f4a18a89fdc188c6ce6339e0d38869e469fa5d250d240696034c81b84bb54dfcc3b4418e1384a31be6cec23fe0a20cc465882bf2a0d240de62b8137df4ae0237991bce86f4434901a500d2c06b003680369c0dc604ce44cf2df806f3017a60be8dee26f8237d6435821ac90d240696037081ba8370217a6099c84c339b31d06430201814cf3c1a710d3c8d3f434901a580d3206e103590375cc3bc1ac10d648692034b01b840dd4373f0bd337b7031c21ba50dd48694034b01b440d64099e45f7057682fa026790d609b860d6537ae031c24a510dd48bee256f0be702fa048982b34dea10c06060421e30c6f4df681ba90aca869603031114831c255510dd086ea434901a580dc206b202f4a1818267418180c08160619acb7591bae218e818ec0c77031e019c86ec83766026722679096804004240218940c7086e84374a1ba90d240694034b01a440d5006b4036c81a840d7006a60367036dc0de01139020729a4409a004230212816900acab66148cc011e10b6c045d42460146426d41ac90d2c563612ce0a2e04cf2b7e427cc1001099c899e426117968ac721ba16e30449e08008480466b21148114c090f07930dd150dc286e24371a1a480d280696037401b100de806384637a18919fb417a56e7e86ea434b01ac9b3c4d958822433590c708c6f4312018100c545a7e0bb88b6f02db02d9c0ffc8fe643fb2d95d6dec865d1135a18280c9c67ee0bd2b718031c231bd0c480480466b217a50c540604026721ac10d648692034b037980d920ce742890144c533c10010dd086ea434901a580d2206b202672267909885e5a08008416020905758311012d4880410010dc286e4434901a640d6006cc034c308282b2a76dcbdd441fc0bd28c6f42609d5b8334adbe03354325833541771196ec8120bb8875103b0019a50cd48cb7208d046a640706e8437521a480d2c06e103592a658bcca259c0dc286e3434901a581ade06e8035b06bb50c5c31ba640c312f437421ba90d240696037081ac9b59412010d5006ad0244a233c24f41a480d68134208b4103a185c3efa0fc088b70b2b0594423e266dc6d7c8dd087141a480d2c06b0034a81b8db5941195192c0b970b313694122d0ebe43b121be41bfe06f8038881c40eda4d8f50a5266da1c9c072a04f384fd826726d01080084ce4aaeb241828f36a683542d9750d24d69a2bce1c4e0ccab6445d5705dc52b58779811fc8c970386a1c390e2086f906fb037fc0e4c072903b10279c0cd4a26b0c9a04fd8294853d82002120114fe054003c4018b018de86e8434901aa01b4c048945d30aff82c533118d0fa33590d6086b2434901a580d8606ea0cef85059b3b88ff821e01894fa1467e171c4130c26747724240c1205365a08bf122d0d3f4c1221a640c540dd718df0a4f1712014f511fc91120e613381437e038799c8c1001095a04ae33a704ac025684cc87ff8158d0aca85450b7506a8435521a480d2c06e803719b48832e9cee82002120119ac8817020601148114c3649434201a080d062f303abd04a808f11984437421a480d8605240a0d06440cc70e1e0737b3a082e8815682d241d080e8cd8e60902871303a6879a848b4163859b42138251c12052ad49a4421c905dd02f8827786c28079543470d8a0207a86e84349037980cec41120ca80524028321b0d0d2406e806ef018e117cc198e12dc360003218d3c513ec869206bfa37980d28104446efa680866b219846bb835fb03c2225b869e286920361837986c0010445b00827d91afe86940374831bd6bf85ffe17cc4402208285180374a65fdad74d6b466b417716bba35de5af00d7890ca435f31ae488ff866b2d69908c4069203c621b0c1bcc05064296014900c420ce7431c21914171e06e94f488cf68240a732dadac7799584a88226b9417726b9c17720d18052e0298057011bcc8de7434901a501afc06c403770d6b80f08b5ba0a0d1016437e01c4c6b8208fe4386a1c410df20dff074f81d880be08c9744d70481446f811c4122cac41428e814d8ba1412050ca4065a4e658167047409d5a4ec2875980df808ff4cb795709ad204f882960149019ce9041432301ba532fe13ea0dd040f613bcd68e0bec13ea6b2e077d59760d66d0d201d3c43caa1774e4dcd6443a588c560aae0c6f868f8d644696e1cd959d48d5a83cac1775ac1418b8111e273a0efa88f6597601a910d4c8d4e434901a581a5e06e1037503678fd4cd6010b08d15e696e357c5abc8726c3cac1df511ec9148207b35776ad50546252d103d4374a1ba90d28069606d781ac80d9c099e5a3282fb80bec05940f1934d20e6ca17c46a48352503c62d538207a86e84374a1a480d280de606d7815280b24859445c702e3c18fc10444f39043890df8074d02ed217400a4877b219ac86521a9f03c59151e35400637a18e12082068205f30339d0b28a1da1bcd06ea434b194c8240a76143ab49d66047f223fd0df81b7e0310815280e260e9603a6818e13b2a06e9434a036bc0b248b8e05c781769208884a003408bae9a37b51e8361a1b110d24069403740379da7a4d3f50c420638437421ba50dd48692034a01a580d6806b806bf81ac8343eb50243290141912fe0521029601e0d34661aed03c221e090c9c04f00be799b68200a12053b0a1d5a4eb334bf878b2d3b469dc1ccb03c22d3c50d240de6095c031bd2082062c20890d7e037405dc84fb41949a73c1b650db48692034a01ba01bce734a69c68cb703c7215542d14177118be05f0474fa95ac0df2078e438683a5c0eaa0ebe02d0a23fd0c3205d0033522cbc2ed42ffc0bba34c1434901b0c0db233490e77276903b5606fc047f223fd0e261d9503c721568e6141ba039ca31be0df808fe447fa1c4c117e0461048b2237840fc1a300d1c052e02980570165d8879546f32379d0de886f5434901a500d2c0d2f0358035bc1afc06cc06d701ba00d8806ee0371835b8692834960bd304ce4303015941e2cb2a559a49d66828221814283417740be2347503c6215280c42059242ca218d9171c0c7e02fb0323c0c5c10e243c221e0d35da06fc03c1214190e600e9603a68147009e0065a42ed214f53c28059c5a5d34651a37813e00f089ccb4329050684b3025b8096a078443c1211880c9c051c047fa57844ff4267912cc0bee04b7012d40acc078443c123c5908c4064e028e0ca952b0827fa66ec078c59e30cf78670286fc06fb838781cde344443470570165d88795437a214400d2c06e319f985e99a0fad0cc0bd286e14371a1a480d2c0dde037a0cbb50a200a1e03caa1e110cca86664320b2ee9a1501e55143e051003c221df512dc12b411ed055d103f3426450f01e1112dc68be0efa9a8942fb019990de4869906a788f69a0481e55681e077d447b21a911a9c8d4f4349034bc0d3206e106b301bc824b017a60ca868ea67400f1642c30741924cc1c0925290cd659f5ace001e2c858619f9817a50dc286e24371a1a480d280696037401b100de806384637a188c208886820343050682f88438918fc064e03c2225b813ecadf9133d077d447b21a911a9c8692069781b841acc05e944cf217c412dc10c421c504a404ab014e820a8877d597606b310e2686a446a7a1bf00d2406990d3c21b840de405e942f8825b80bec0784433301e550c9c438a17fe33b64252025580a741054597606b310e2686a44d4d81bf00d2407954e7721b0d9a4c177166fe3381437e037dc1c3c0e6f03a881d800be0b3a54e6881e5509860656050724468332cce39672e079559ce03c59654a08ff447f222fd79641618335804ce4302018198fdcce001e2cb355434901ac00dd0ce3e11fe88bf367f058666ad077d59c3a23d90d489a9b03490cd543cac3c5911ec9a9b03caa1930641a19aa172e4392654acc460d1c15c0597621e551bce8510034a01b100db4cd96659032d5197cacd890d1c15c043caa379d0de88510034a01a580d8806da0371817a517fe33631922878e99a8048199962cc10666c8bff19a0a1618668e079559aaa1a480d6006e80c2504ce8240a1b0c0db2334803c72cd2439dc86fc038981d3421c89a44176d065239f90aaf66510cd64f38266b00cd804ce4c99984a878b2ca95257e9a140c04017400f1c8795432a8cbe1206216860bd286e1434901b30665a0f165952a602065f41e560b0cc1ca664e3317078b21618e6d4c90c2d141440143c1d3c43caa1e110c88066646ef2377d0d2406940370835fc1b5e05e94f8584fa998881e5565f48b0e0df326e20891c12053168186f1933223fd11fc86fc038981d3421c88bb642498128048b41440143c079543c221910345006664267237790986449e0b0a741a65d21df61abc06b006ef019990cca8644030281808343eb24209750654208905853a710a66195f15c0892b0de6847b21a910d4a86a646a721a480d280696069781b841bcc0daf0375035980bd295c00267218100c6a9a9618df04a404ab01df5359886a44352a35390d240694069781b841b5e0d66641905f1195201e3964dc1a1402a50caf114cc15c059288379924ac6b3265180795593a823d80efa85101925236bd0d2806b103748267912dc05f403c2218e1161e0f164c5a0ca9411fe88fe445f1de6994704019937015280802b275047b01df564a2328c03caa14406514b24a46d7a1a500d6206e904cf217d00c708b0f078b2602010be0430103f06421923066682880c9291b5e8694035881ba4133c896e02fa01e110c70b27d02c48f168c5a061bc11feb264445f01bf0366e0751642f06a546a721a501a5e0daf06b30495c2ca4129012ac077d4d66269e10d4a8bee02fb227183a881d8190bc1d3421c88bb645c7017400b248dae46d7a1a480d2806d90374818840b408635457b863883a8a1bf00b9a43920d1c15c043caa37990a20069206d7016490b288b8e063f10e9888e155e82ad073ed0ca473d20dd04e4e0984103a0d600dae026722679098605e942fb02fb82c8c335919cc0eef03c8055852d32466208008480466b2144c0a28076e046b023dd0d488d4e4349034bc0d2206c30370835980a0c8504432c81308bcfc56d8bce41001116e047c4d3c21a91096c44f20bb8b20d0ead219a915ae856c4306817f82f8418b812fe755e2f5e177234f084ce4261817a50bec0bee0b29209e43119c37832505f0845b040e825408f7830b07fe830b07e9866ba79bd0ce8067c63d71bed0acb04814d9b843ed0df80e1e03af023f963b88cd74f212c7a908e008df033a019f444d6198209028cd7448b21c450e2486f906fb03a5c0e940bb642d501a205d74bf28161cc76a0a7a990b33ed04014240ac5a80f2a07dd03ff01ff41ecc077c03f483f7d6344b15318d2824590e228713438a21be40df806fe0386838fc1cbc0e77039f03a5c1bee0e76047fa23f908e4081f441b01078083a31ac429a0277819ae8c5f0c6101ef1137e867e062790dc829ea335d18be0cff067f02edd2e862c5a08e008fe5834870d87f72c678548809de3b7f04014240ac5d062fc09164388a1c490e268714437c837d80df806fe0386839780e460df7071f023fd11fc853d42308207d107e09de0dbc03e3925d68a8e02aa818b837da158e365a86fc038f01c901cfe074d03ad043ed13be1b6d22a304814cb581205122c8711438921be41bec0e9703a52deb83470c1f9163c315318b121e8c0fa4b1540fa9040058aca12b0095a07ae03d801ea11eac8b66336930d758ab027798a3c3ef916cc1f8616ccc35e09029d49186c21c351c3c86f9037e01c441cfe074d087dac4cc48b41205627a09164388a1c4d0df206fc0386837dc61b0b652125e1b2d437e039fc0e9a10fb5662214580a68313242ea1b6e986d0c370336cc4b20c708c6f43119e7282402335962088b6603dca1dd40f1c0625031c21ba10dd286ea434901a500d2c06a8035a037980d7006d10244a10f809b489b64268218b862120f96433b02e5c09700ce742ed214980ba07caa0800b09445c702bbd082c44e608008480478b03b9c1ede8fd74312818e10dd086e9434901a500d5006b406f301ae01b2c06d10244a10f809b489b642682c39d61288b8e0577a105817dc153219ac87c9433b02e5c09700ce742ed24a280a4c0ca702e81dec83f722d983fb41fb516cc1fd620781006612609de18660c3491f5ec2ea619e87900e4807ed98508c28c54a81f2608008cd6453f029fc1f3c07e407df2158537da86cc4367236790d2406960697837980dd406f13343056e0200a1205615209164388a1c4d0df206fc0386837dc11fe88fe42308207d08e42c580fa90c5f0d96a1bf01cfe0b1621f72d2e0a7b2a5339211b6a0bb504814231023fd0e1a8e1e437c81bf00e220e7f087da245961288b9646fd051e3c3b0cd645e7818e818ec077a079301fb90cc48dde4378a1a481a5e069106b303678080089de0edb81339081c84250acb0cd657ea8c1c50c740c7603f723f994cca06624378a34bc1b3c05450acd04005835212b0095a07a303d70999ccda4277983441be5805c100119acb00a18248a91060a08a7e053f81f901f7c87e043f0a1585329606cc46cf218e10d240d2f06f301bc40ccc8665467719b89527a72401fac87ed0ca587b1cf83c188cf3841001080284815805a1be40e1a08ff447f222b808e00472048b21c4d0df80df7040fa104008c03030453f015041f7c87e043e4216d4f7e4100119acb00e53210c05d0b6a077403e5219d837101e72104f031bd081c86e8455701a480dc20dcf06f30bcb819ce85e9432a0190c331c1f251fac86440dc40198d0ca80656066b219d8de2c72400f9287ed54a92fff0903048147cf03ebc0fa4a66207d32bfb55ff808fe4386a1be40e22071817f409168200a120508e00472048b21c450e2686f9037e01c341bee08ff440fa22b808c07b3a549e9ada02a2819950caa451e080285dc42380175011fc9dd94386a1be40e680741074701d700b1a05ac43068bf5d10ae2afa094690ab59b5040042402205c0818090f03c803c981e2c878c42da82778e4e410010900856017ac2205c0818045204530243c0f200f2603caa1a38161c2f8f03c62277c3710048157c8abea411fc870d470f21be40df8071103a083a380eb8073003a68b39848b4100509028cd64238011c8122c87114389a1be40df8070d06fb823fd103e86760230079c80f088c6f432201ba10cc68692032a19d083c72a748c89c100509028b1e04ef8a9645ee886fc06fb83878365a08ff447f2245908c2071143892207d0df20df60239039781d2e074a17b381e0d5bd619b55bf10481466ba1c4c0e3c072403a681d68122cacc4429a0bd9c0f069b6a3aef0fff03170223c0a440c6f437421a481aec06c30eaba14190c0a0cae032a016e4e30c33595e7c8bcf02f4019c80ef407fe434702c3813be269146ef21bc10de28692034b034bc0d2206a8034f035982adebd065e2e73e6080084ce426118118200a12055e1a10fb437e037dc0e180e1e073381cd81cde08ff447f2bcb1790c31bd25067caa0cac04c6181d04014240a1184365a081f448b210b40e22856a437c82cb8d614bc715e2e081f446f0443448b4bc5c080285dc440fa10b54f841005103c041e0c7f815a9157e8470047307655345263b6080084014240a16100b142d19047fa23f9115c0466174b2167008e00472048b21c450e2686f9037e038fc1bee081f420801184106c041d0230027780cec2ee503ee81ff41ecc077c03f488278081c84c21710879c8eae4100119ac868e17628baf514fc054103b881f900fc087c843220bb5019ce8654031606798331c12011bcc86f6434901a640d380dae03740355c0b2a86384ab78172015ce1e1e09130fa6569aa9a39147e0d7f44dfa1a50187e55ee0800aeb44256012b412bc076903d12b801145e86465d648eef45c92ea742ee86f995d5686561509a1911754c3ffc54b216e60eda1e723c610cd6574fa1dd10eda9b7e0dc4019104d00339e08008cd64c1706df8081c8ce74261019500a48814a090285dc466bab69d5bf0ae0c051f86c545c482e374230027785c7086f9038401ca01cbc0e97029ea1484127e091650f7a1c490e26883f06fb01bf00e940e4e03a88b4b80bb48676033e02e382222896604bb017c117fe2e654347029980fba07fd07b301df00fd260ce5cb807dd03fe83d980ef807e907f72a7dd3048b8ee5c9e2e50172b21e8c0fa8ac691f4d04005725212b41eac87aa42d899b4970a07e083faa558553aa06ea46571589972281fc1195c2c9e4f3922c3971ca19505c7c1d064332a190824cc447653fa18240f44a79c8209a78c2378a335a3bd2120608028481466bab87d127e08de0f0ea14f50cfc0e5e472fa1be41bec06f8038281c24103e9b19020e89bf8240a237c149e490e2b8095511bcd04014240a24590e228712437c837d80e100e170232a207823b4100114fe054103f0a16c4195c19134aa985a29705228fd66241205122c8711438921be41bec0e5e074b81d285bd666d6080084ac0256825780f449a1f427c265fc358c12055bd4ad971662024590e228712437c837d81cbc0e9703a5014f55a5c6592090285dc466ba317c5bac84a0049f824f85bbcac9f02ed2b76474bc177119ae8c5f029ea39790ce806f9038e9ade8200a12050bb88cd7462f824590e2287124389a1c510df20df6037e01bf80e10071a0394039781d2e0e0e070b81c8c0e5c074a03ac839381c7c04d116d6014f5149e052a1697011d90bb4881e0215079a10cf81111462f217a825ec335d0a682c9f152ba56c42ed4335913be2cc316740b5b10a2c0a3f169a8b65c5a482d9843470b6250c3c2c7e1eed07fd53950cd756ca233fd6c641205122c8711438921be41bec0e9703a52d778240a128039806cb60902ad74048b21c450e2486f906fb03a5c0e942d7714e42a73c593e05da45d721a0438c2993337030cd7433a02e5cb47c120509402d704cb31b2d94e42a73c0a3c0676589b0481466ba6c545a9a053d49ef839791cbe8730437c837d80df80711038e81c980e0a0709071b024593b9604d20f0eab31013ce0676033e02e3858aa2d2416668b4d562b41205127e09164388a1c490e2886f906fb01bf80e080708038d01ca01d2e072e03a5038f809a42d2e02ed2b1545a6a0b9716922d2d8240233590a24051503eea1ed50d1cb1fa3b0c335e19ae8b8e033e0b1540ce8067616668295d0a12b15e09008488077781df10ee8876c43baaa7f40d1c062e0ca58c6f8240a335d0e1a870e470f21be41bec06fc038881c740e44072603a083a381d3e075803ae01c140e120e36039001ca40e8a073003a682459125e2ce604ef8b3c00a7a9e1d429482e380cfc04d216318b3a059b2877c4347237d829a0b27c0bb485d00db5028fc54be2cd947b321a39528c11c00ba805da45cb8335d0b1a1dd9564f816b10a7a8674055b814a065fc163813be2cb3066ba134859862cc70f0ea2e380cfc2c631658233590c3a07fd47bb21a3808787fc20a2c05341642acc185cb9e1d83f4a1a394aac120119acacb0461b818700f88863648600223c1bae84894ab781a6410ee649e19ae85290db51d78963ea14580a682c8516538b27c0bb49b6a051fa9ca83470b260593e05da4db5019d8147e051e589f0cff19af0cd64673a379936fc869203741b8182ee2335d0cec067d067f817690b3085d0054f817c117fe2c8a466b26df8c384335936fc0ce7432a079c8ef64120119ac851503eea1a3858fc19b60f6b043c3fe70481466ba14f53c3a86760290814a00944196a0294819f00cfc09e702690b18c58d08fa643eea1f510d1c05b158b12c5714e52a73c09fc068e58bf04014fe2a1379106e110609009e704cfa87b4109129f1845179f158d6d1913962a8b14d4e547f1531f811060d1c2c484c7e01180539e29c84f3826ba124cc1ed0431115568220811953f8a04fd54e7812f50be279c209008481466b21228122e2a60434601a340d1c052e0298014c814cc0585154aab0840f2a07dd03ff01ff40ef80ce746f321bd90d240699034e0355d582c120509240496024a2b04954b2abb455fe2b1315d80aef058282c16160921de857341fba0ed22b9a0f51077115cd0fbe8240212050bb88cd655ec01f250fa40ee70673a37990de886f6434901a580d3206b006bf01a540dc60d570244aafcd18fc2ba0047fa1178117e049207eb285dc191eaf9e090285dc55f283f5d530c2b2c445701178092409f750bb825b80be08bff0bd3040042e90af7957be040e420a099e82362bd98200227dd096c046d02072112159ac100109008cd647ff8ae6908680435043701220090a0ce746f32379d0de88692034a01a580da00da7037001b8c577e058242c0a15545d3c31580c6210d50bd30400440b810301e4c104443c2237990de88692034b035f80dc6aeb6117c08ff464baba08240a177134669aa7463f017d80bd28bff02f82ae8011fe845e02492177838721c411bec0dff03b201d895c64ad14571008ff470f21bf01cfea92a09f48d7e46bfa1a480d280691037081ac5532c177144d605f0485d1ac08240212050bb88cd6445701178117c08bf0249085dc0be08bff15a88adb50a2807a307cf03e3d1f4c87d451ea0adc5191e647e09f48d7f434a01b34bb84335919aeab510673a37990de88692034b01ac01afc069503718ad7156aa8c7e1135a19d0f03c1e880f900f9643e5291e00bd28a8f35fd040044fba12b055e6a99619ac863a063b818f00f9a8fe651eb013e90d848699036c015142ca412050bb88cd754c30acb108bc0493045f8124842ee259202f8289ad19ee06741224247c82402335919ce8de7437b21a500d3206ae06ab9bc6847fa1c350e1c8e1e438821be41bec06fc06ff81be00e2c0764073f81d340ec40520029ea2e7808028cd742ed2345846e829530e7ca47c824023359186e061c067303bbc0f20063643742375d0d2406990354034fc2e4c122611fe870e46fb01c580a4024ba09028cd7474fa1d414ad606f906fb01c341cbc0e9703a50762847fc100114fc0a7f07cf08e9843b21f860b142adb474fa1d410ea28ea6437c837d80df80dff0386839781d2e074a0389837f811fe9d9211fd2abd4386a1c391c3c8e1f4388276150df20df6037e01bf81bfe0749038b039980e60074d039c01d880a40053d55412117809028cd74249812480bb4868812b79dbe8240a177111fe88fe422f0124c117e049210bb817c1185e2aab437c81cc81cdc0ebe055388044334c100519ae86f8038881d243b2a081f4216010b4553a05da45d721a280d1081460e98874d46fb01bf01ccc0e6f05538ad68f1fa39287ff81fe40ff40eee078f81eb41f5c07e307fb257011bcc86f4434901a580d60069503718a9d454ca3e5e080285dc466ba14d0403405f05135a1834185e0c96033e02b59403624ba117c051d047fa1c350e1c8e1e438821be41bec06fc06ff81c980e52073003b10802c29ec8e8d099c84c404cf225b82f4c1481524410010900886e076ba1db10c4a40e21b6c9b861b6f1b62080305fe02fd066a8d6d1f1883c8072703cac10010958a55a1eac0fd743ea01fd80f1c724218be056e162d239552d80a6d85478a71254800fee47eba16d43f84a8f41fbe85b01fcf0b6631f72a0b14e90a75453fa2a32550d03d580fc207d403fb2a2e83ee81ff81ecc07e905870277c0902aa254249823fd1c3c86fc03982a11866baa8400a7a8e5e4398a1be41bfe0749074f017690ce82eba0b6207aa07d301f801fcc09df05872a128dc40663833b2a0f829ea1485504c33593d12865506539bc5845f8a76c47fca76c11fe88fe422f022f8117e29d214ea8a77843de883f14fd21df10ee885b10eeb29f307f7219d819ac9e89432c01964de2c19d853da8cae3d130ad742b5217e8553c1fc11f2c86441371a17740800854a0310860b80c70840e4374a12e40d2806e638711021437e03a594eb41c351c3c86f9037e01d240e9a76fa0ffa87f542d887f283caa1e310b621e3a5390a9ca42d881f05538c1ee61f1ca9c60f7907b843e02223c2180a6061ffe07f903fd03bb81e3e07ad07d701f8c1fec87f442c28277c195c06763d130fff02ce095ac52a2847204730a600530c053d42908a6840ff207fa077703c7c0f5a0fae03f183fd913bc05855317298e422f023fd0e1c8e1e46fb01bf00e2c074503a68a54d173c0401449721769083805aa05a7016654bb498bc4f9e8b9e4fff0676066b27a250ca80656378b07305314a1bf008bc0e1e11ff156f52f1073e473fa1be40df806f80388838783b2a23fe0c4a043c52a9199542c50858418be27cf45cf0117811fe870d4387238791c3e86f906fb01bf00dfc0726038b03abc1d6e076403a681ce013ce092e42ed221f82b0405a9133b818a00ca21a02095a65ea25d21efa2e92113a3cc88b9e2ca30c5f047f21c350e1c8e1e470fa1be41bec06fc037f01be00e020706038e01c740e440726072b01cb40e820e8e03a481d600eb80716071b01ca41ccc0745075b81d900e600e7f03a681ce00a7a8521145b279910b0828fc10b089f3d173c045e0497221fc162c840142ee29f3d173c081e022f02258125c841c043f020dc09a2290902d7299dc15ac858d42f822cdd0c140c0f0328013a813cc831e0bb88c5f055b817c118bc28fe052ba13240a1a89e6464f89fe852781328275410050bb88cd7462f819480d12067605cf017690ba005a602d40a3a108bc092e443f81070162c8ad6533b99cd8200a207d51c88560500b0cd6545b899884c8426651465222f851aa06510340230fc13bc28ce431c26afc374417710bd40cbf45278a33509dc062e0f3a8cd683e023dfd0b6a3e3a0bb8892e538d0a3050bd40cbf452782858112e217a0bb88c5f02f8232f813ce04bd027e02c590ca205790d0108bf36a5040142ee23ffc0ff207fa077703c7c0f5a0fae03f183fd9511c07ec42da81fc5117e289645cf824b94e3a05f045ff832f813ce271b04ef03e5d512e081f441f8161904dc104142643ffc5124852a130287c393e7a2e7c0820284c125d0560142e8a2284c5e9f3e19ae8410022f0a20c16bc8d160bad156f089d040042ee2335919ae8fff055b817c10be228614340814a81a2c07c342d6a13b80b1a8b1e02dca36d90dba8692034c81a440d500de60be8a1bc8081c90584673a1958098a066343209d4e82eb016b50b1a8b9f4e3b0cd747ff819480d1206761422211785096058d1426a2adc197e85850f44a293c09dc1f0e0bac16b213be92ee0bb88b9f138e815400be08ab74fd5070d11fd040142ee2317c504608fe4386a1c391c3c8e1f437c837d80df806fe037c01d041d1c074903a2839fc0e70081f42ae017580b58858d445f82e7c4e3a05f0430402b5915ae854d162f04014240a17711ffe0472047302d58103e86f8437d275240df20df603f8a1c340e640e6e075b01d7411fe8cbf4457022f8092605ea030403e5d15ac8644136b0aa785cf09fa44ffe08fe438726b0d3fe4100508e405aa44d5040142ee21c350e1c8e1f4f3221be41bec06fe02c501be01ccc0738040fa15704cee05f045538182056b43ffc163c08bf02dca23fd31de8db7436ea1c391c3c8584034b01a641bec06fc037901c580e8a074d04972176910de05a613c52166918fc198e08028fff1381023f90e1a870e470f2387d0df20df6037e01bf80df00701038e81c880e4c0e56039681ce41d1c074903aa01d600e2c0729073301cf00e8a0764073f81d340e700eae040fa19d84f0c279745cf09d1d0bb4856002ae017404aec8b1e045f816e5125c8db646dba21bc0d24069606d3037993c9c3ffc0ff407e313bb0ff6866b279910b08267f13c529dd90ce4077a0793278783ca81f740ef809df41430cd647ff830dc0c3807f94f3229d1d0b08056002ae018d14aec86ea458f01a581b6e16e608008fff13b3a12b412bc07a303d6a9d1d0ac0055c12bb22c780b728db6434919e282ee23ffc4ea88fae45cf079914e8e858402b0015704cee257642f822c7817fe09df02dca36d9220a36de0bb88fff138c09d1c0fd885b503f8a22fc173e271d02f8215780bac2d7a0bb88c5f05cf079910bb4a73a0497222fc4aec855e02f8245544c602c5a0802848142ee2317c0922271a026889c944aec855e042b810b80be08c5e02750295d3b8489e6464f81a010bfa27fa36a485a5138e86d7d0ca00b374340215e82a944554193c2cde0ca013fa18be0440162d0fff02b0015704aec8b5e458f022fc173e05b94497236d91b6e8692034b037980dd40cd64673a27780bac9b0a42c219848200a12051ffe0472040fa1be11bee9d49037c81bf00cec070d073703a5c1d6c0763047fa22b8117c0493135c81fe40ff40eee078f81eb41f5c07e307fb21fc54dae3e5e19aca6bc0331a37790de08692034b037984c7286ea0673a1a14637c2779362c17711ffe054408aa817c10ca20bff0b3a24458187e07ba44b3828b83d7009f742f4a44986bf416204d7a862104b7015280c709c38494f06e98f44a33590ca81d6d19cf05dc47ff8176921c885d002d4816104ce48560133b817c10ca20bff0d6022778187e0638437421ba50dd48692034a01a580d500da60370837981afe06b206db81bc00b728b76533f89a384d22268845e703bbc0f208b7619ac863a063b06638240233590a24051407c7a191027d4100119ac8ce75341212b412bc678a0bd28642032a066382002335914fe054007cf01f901f9c1abd15ff05dc48aa82b590bf205f8358126421331099944cd687e943f0216d47df499a41ecc99a24cce09de4cbf07aa42da87a883ff23f990b6a1fba0fba8fa642da87d293218194435808c3f031c21ba10dd286ea434901a500d2c263946bf81ac847a491161322a991c1fac87c947b7a190809700a2e13ef05b50d5687ca8d5687ce82a51c3882f8a63f83fea1fb50b6a1fca19aca639434901ba018de8c5637f30cd64370837981bde05e94673a18a81a1e9f2a3abd06262e8705dc466ba977c0d1205f042f8a6268200a3979204e1cc208028cd75302023f90e1a8e1e437c81bf00df00741074701cc00e9a081f429ea14a81a2c05ad45af216350ab8260f42e605da87ff81fe40ff40eee078f81eb41f5c07e303e1a1fb109dc44d60802848147ff811c8103e86f84ea481be44b94870d072f03a5c0b5208ff429ea22f80926052a02ed01f0d0ff207fa03d683eb80fc60ff643f8a3e5d09dc0644031702c3837100c6f4331a1ba10cac449e0802848147ff819784b7e25ca42af02adc103e86f8437c81c341d2e08ff447f2124c0b5205da07fb21fc50b6a1fb208028cd752bb21be40e1a0e5e047f214f508e40d1612cf881f8200a335d117e1d49047fa207d0e1a8e1e4239015780df206fc074701cc021ce2d7a19ae8fff124e81fe40ff40eee078f81eb41f5c07e304ef0934049f4256252b5896480ce896620df486fd4ea4837d80dfc0e8f03a1965282ee295bc0cd2866842fc8962c2f8410051d7c8762437c837fc0df007102047048142ee2335d1ffe226b4334a325819ee0c970304895d90df2070d038d038fc11fe84be024882c38137e18c20f750401437c01d041d1c081f42c6811c82d741771196e2076128c05f0874fa1d451d4c86f9037e037fc0e1a071306ff1db48200a3ffc0fe8a161033b0951117fe254e475f21d890df20dff037c01c40103e88ff441f822f81f2e8b0e41370fff1135a32580fe285b003f6230bc0cd2865205871e898200a12050bb88cd747ff894584a3005f0474fa1d411d4c86f906fb037fc0e1a071a071f81d741bfc08ff447f2207d115c08be0248820fc08e20f974330019a118fc0cf7025f026fc0f7489670517027dd1afc8d7f434901a500d2206b14747064a10b806688200a17711ffe0ebe475fa1d8540ec06f906fb01bf83b561da4074f81d900e7008ff447f2207d0be09155045f810b40c9407f14340216c00bf00ad60fd904014240a3ffc09260495047fa1c350e1c8e1e438821be41bec06fc06ff81be00e820e8e074f81d700e40073003b10207d0a7a883f126f892c03fa4177119ae8fff0239019f00cfc21b20335217c140340bf603f6226fc161e23c20f750cd742080117811fe870d438721c410df20df606ff83a7c0e00071603b1092ec125c867c02ee219a944d6249e0be10fff0437821f80f7485880312818e12e9206e8434906260226c335d1ffe24a84344814a83b0a07c3489a87ec866ba3ffc173e067c03f8a19a144d605b00330280c43f642fd8ae9417714724858412442117811fe870d4387238790e2086f906fb01bf01bfe0749074f81c580ec80e7f03a681d891bbc85dc42c2067605cf0277923b420b90d348d36434901a500d50069d3e7305dc447f2871039d01c361f2c85b00f95218b42002120119ac8cd745ff8871146c41e070233089ad192c0cf7064b8912048928a7f02a081dc40f100f9e03f203f38474c87e14617819a50ca4244e434901ba018de862c0673a379d0dec8694034c81b681aae912e090086a8036c812250ba4169247d0910608028cb70239019a5103e8c2f11eba3d28200a120119aca42e463b018f00ce4077a079301f35478c081f441f88c390d2406a80361812250a46141a0900a422448781e404740878e4617819a53ce41b7e032908b108224100509008cd652070903d0a26051403b703e3d0fa48c2f11e3019a5103e8652041f887340a0c911924a723ee480304014777855850f9886e8437521a480d2c23c6034881ac8103e883f4747040042402335947de8434021a83b9d0eea8c2f0dbf060900cd28ce74227279c80ba2065202969dec91d6a3d28200a162847ae0ee703f6882b83e4c10050ac023d251eb8207d107e047211d008f1047a823d611eca16c00eea209b1f2d0774104d87ca91dd048187f3216c03fb43e990b601f5208028c5f058b21cf90e8086f9037f01be00e92074e040fa6ce02ed41be13b9e1bea0fea85b00fe506250200218e1386e06ea420721a5809684ada0df08df7437c81bf00e1a0732073b81ce811fe8aa602489743837c81cf858b430bd0fa41001081ca3a30aae81f340f9817a61f7c87e042d807e1820021039096c267a1e2c878c42d8078e8240233590912851407cf03ebc1f1ea1cd09f120085099227791c8c66450b048dad08bc08ff4386a1c391c3c8710437c837d80df80dff03a483a7c0e2c0764073f81d340ec423783cc90c5f162d04004240210d010dc1ff01daf05dc45cf08dd046e417c20c9410ba0d011dbe465b87614b28c17710cb806694305050d90b02161042ee216110c5a2ffc4388846611b0a1ec10d64100109008cd651952205808680435021b012201dde077a11a383b9d185e1e070334a6df830480652065b811390eea852d033b079c84586339e08028481466ba8cc108e408e6040fa88200df0876d437c81c340e340e3f075f023fd097c226b4248833dc137e0ed74517228a83baa781c44d685550d82032583ba4335945de8bcf031d031d818ee063c033903c980900a30803f7230bc3c0e0669432e032dc441007f650f7a1f35107e230e434901aa00db2048942e905a1834e01ac0133c84b60854a1298b934100545e807f642390207d0df09d49037c83f990e1a0e5e047fa14f5115c0521028321b0d0d24054506d7059482aa816890db286920366056591752408511cc06fc074b21ce866b288200cec22da467301e402ac286e8437521a480d2c06a80359055bc099c84c230410400424028ae10818045104530229c121e1d3c43c2225b845840f1646178781c0cd29e720dbf01948196e104443c7214900ba277b245801e0744d70c7e064b027d90f1886c2454781a640db0165209008cd65144a14480a260514028a83e781f1ea29c10f7a1f51107e21cd115181f49185e1e070334a494d0ca46b063c0e226b42aa831f809f28d7f491405658200a120519ae8472040fa1be10df2070d038d038fc1d7c08ff425f089ad09220cf704df81ed512ce673e080084015133a29f814fe05411137a32dc08e4081f437c275983a9206f907df21f810e1a0ebe02b0a23fd44d686cd4457031f80d280daf0b2921d3047fa22b8117e87ae21bc1772103e85da486286f88200a120519aea244441f8207d43de86f84ea4832dc0df21d66038681c681c7e0ebe047fa12f80cd088ae0248831f819ee09bf112283f590f928f6f44b3828b80c4a1e894ef221528f5c479c8e2fc100509028cd750ff232dc08e4081f437c275243acc06f9038681c681c7e0ebe047fa12f80cd08491067b826fc444ca22850e68335938be899e4316169e83e525cb03da41f25439a04004200a120519ae8cb70239019a50cd0881f4617833dc0df087c9437c882780e1a071a071f8103911fe84be0248826fc1ede9e72021e828b80c4a52aa117c08ff4386a1c390df20df6039301ca413ce0c9709fd21f310e9823fd117c0f9650e6887281fae8c2f0f03880a8334c335936fc0ce7432c1e898200a207d24bc11da0c58343e08008a7e053f815040fc087e150ec83ef9185e1e070334a19a90ca40c7e02d1216510db286921b5d0cd642b0a6bf50d989bed434292b98386a38790df206fc03a481d34b884100112dc04b6205b04004c248617c133c840e48779e698200a23f90e1a8e1e438821be40df80dff037c01d041d1c074903a681d88103e8b9e02ed22eb9196e21ae4334232582c6c32dc0abc16ba08008cd64256012b412bc0769077f01e8c0f5c21914233023f91c3c86fc0398014f50cec0521026621ac10d648692034b01b0c1bcc06ea0c2605058240213310d608692035401b0ce9ec17710be08e9f43a821d451d4c8b9e037c837d80df80dff038683a5c0e94071306ff023fd3bf023fa0bcc19560fdb05dc42f5085840c940b9e10b80781c334481d8217406804b3a01d8d0ec88765437c837d80df8071103ae01c383b96207811ff067419af04014240a177119ae9b0a0f24863e40a7a881f4f32023fd11fc88be0249810a808e20472087222edd0df80e9743a6238dc0ea2075e037c837d80e3a0722039681c80427a85ea0e7721a243304177119ae85f04871212f819ee09bf033a013443cd08c163cc504014240a3ffc0ff207fa077703c7c0f5a0fae03f1827784222053d472f21cc10df206fc037c03a7c1c3c08ff422f022f8092608bf040fa3e5d0fe2883f02c40335d0ce820df411504014240a3ffc409888ae022f022f8092608bf024883e5d0fe2a0cd474fa1d410ea28ea6437c837d80df80dff038681c681c7e0ebe039181cb80eba0713038f037f811fc881f4eca820fc0854047105870177119aea0e342f5083950d1273aa0cc0064a40d50cd7506f21a240cc08bff41370cd74334231f80ce80cf707ff812f8137e07ba4268828b812ce1e6844fba18a41afe903018df0cd74587019d041148bff1056a0c68ee10a578200a17711ffe20b34617818240fd8a08e03fa282b90df486fd46fb01bf81d1e074a03a1816340bac2d5e08028669475f21be40df020a2103f0401432e032dc4144081f437c21be90df20df603868385cf35c20fd04dc12010d3c06aa3c410cd6434aa6fdce1241001090098490207212d8133c985f0359212252ade0696044701a7844f464780bd2975c48779aad82ee217c10c94206a503b042e80d00967403b1a1d910eca86f906fb01bf00e22075c03870408411fc9d950cc10401475f21d890df20dff037c01d700e20081f447f211c808e21982080285dc47ff873b93b561da4033421bf011fc881f43b0a1d9408e4042d037f045540d0087f4439c030fc0bf00ad6031c264ac3f645f8c507c30bc0cd2860e475f21be43aa417711ffe08ff4386a1c391c3e8710437c837d80dfc0dff074f81c581ccc0764039c01d8840648584058781fb13b0aa01a02f8218340c102b5e0cec80ba0bb89d85500d179d866ba80a50cf8066843291e898200a1771125ca0104ec2a80680be0860d030402b5d0cd48ad6500c0325808382a9e0c9406180cd505dc42bc015e40d00864a0667017c10c1a2b5a1ffe07ec4dc007790f44c31383404325c09fc95b913cf1f0e047fa1c350e1c8e1e437c837d80df806f8039301d041d1c0749074f81c580e52074503b201cc00e9a1fed0a7b0625031c252a026d418940c709f4015dd04004ff2a12b0095a07a303d701ec033683d9a1ffe1f794fe181fe40ff40fae03f1827780b0a0cd747ff87c941f2e86760f38249983f969fc905cf819f00f8687f144ff219080c4209663543092e44379f84866ba293c13ce067c09fd0cd7433f09be8f322161013bc04004fdba29f80a80077103c403e780fc80fce3e9f0cd64fd5218e80ce4077a0793019991bbc86f0434901a580d50069e3e791fa83f2f17680c710480466b214480a2a0faf05cf024b935b40666463f07ce00d008f8f44ff2259809b819cf0f6b04804fc523bbc0f20156143742375d0d2406990354034fc0912956f2e4d0b9e0497221bc0cec1e70493303ffc0c4206384374a1a50371006d106df0199915de86420b9504004200a335d1ffe079503ee81ff80ffa0ff643be01fa43cc8858404ef876fd3c528b9e0497217693cfc886f043f03458175c8676032907791103e84720f3901884107e055c0637a7090081c85ae4374a2a5c0b1a8694058f155a85cf01201125c886f033b067d409129f42461f81a0118fc06664ab79f3f831c215d925241ba60de08696034f1e1e85cf024b910de156f113f05dc463f019100c86068047d3230fc166e863848aa81ba10be0869205ff9134866b21b841bcc0def08fb05e987ff81fe40ff40fae03f18277c3e3086f0434b01ba80c708621033b1e708333219950c8677921bbc86f0434901a580d5006c90ab78a678457022f8117e7c1a0a3011ed42b8815c02cb465ecf38410013d869edc0f6fa7b983df21ed8453f015040fc086440333244702ca433590c740c77031e03f990ccc8ddf437821a500d2c0d7f06d781ba809f4859442c9a297815be05720c7107f24322019990de0869603750277cab0c1f340f9807c83db1040042560257833301eaa0b0a1ece0f69827783bc8742213bc1ed043219c7683e521908e3b4120119ac8512028a03e991f1e864435471c9007eb23f5d329640f60f2a07dd03ff01ff41ecc077c03f481f391fce8b0e04ef1eb485f7a27dd1b9c8d2f0d830400424027a41191e062102a507a59386e0638437421ba50d2406940354036980daa0daf0373012250b2c859445f7a2e3c0b188b3e059f812e43ce405834224040e831087a250c7085180f451df6834a0dee8ef207a250a3006230efb218e1206037ba09008cd64f39031bd0dd086920354037981bde04894f040ce7866b21cc00e9a053d42ed219d80a4205d00f39031bd3bd812b90dd11bc819ad190b3c791be63a0d0cd74f07878750cf819a208ec23fa173c176a2ade6f12080284710216013a852bc38790df866ba0802848142ee2335d11fe88fe422f0124c103e8bb74872211c41d2e86fc037c81c300ec01cee438881c880e5a06694607877d40ce8295e090287304398a1bf01bfe0e1e074f1b0b8f1f843ed0df878ce09028492024b18ef8240a335d122c9b370388a19a10df20e97033e0bb7866ba1d800cfa19a208008c6f4e1201ba9081c869602611114824021ef10c4a1749031c210f00dd086920354012252ade088e089d04814f0a21bf01c3c08fe449f812800a7a99020bb50481439801d340a7a84a20bb5048143b021d890df80dff039801c40d8642938efbc12051d7c876043b121be40df80dff037c01c440e92074d0388023fd11fc84930eca968f85d30d0f86471aab8200a23fd11fc9d950ed9277b8085413aa0802842c08ed0c6f4687a56f837441be00e22196f122d04014ef184818eb69dc08238011c8122c87114389a1be40df8070d06fb85eb440fc120511fc870d437c81c440e820e8e048b216340ba816b60df20df6074b81d28b47c23fd3b8e23fa32de08be122d04814ece9021828e04fd8244a148c80bc23f92ad814363b7476f239203f7e19ae86742e211d073b7110c5176d060203029d5c8ece1d53820021599082c267a11fe9d9511fd04014240a245908ec845e070ba6b6c40fc17710e1a8710437c837fc1d3e076239d705dc437c237f90df20dff075f03a98e75c237ceaa433593abc06590673a17a50c46157a0dc304014240a11c8eab4100509028cd74ec00207d11bc0472048b2124c092405da429ea34585d741c413aec8dff061781d88334c120519ae88ff447f21178122c893f0250014f519fe176a0bb8870d438821be41bfe0e9f03b1017c10c3019a61bcc86f4434901a580dd006e30ca38c6f82ee21be11bfc86f906ff83af81d4c17af0cd3065806579d538637a445437541d8039dc8c2f0cd30522139d081f42380117848b433590bd29d4c4370a1a08ce74235c0a465f5a0bd2865a495a86e28240a1be11bee86f9037e01c340e2608ff447f222fc08e0245a087415d63880141208008480422902298e82c1df53a509d2c43010181418de86e8437521a480d2c06c303531cf582f4a1b850d2406a411ed1d0a03caa287c0f089d1b02f4a1b850dc48692034a01a900d881cb60a0d0cd64261828390d8686c4434901a500d480d7e03740379c359886384637a297c0c54118909f51cb2093186658dc40665832b072bc66b4739418de86e8434901b0c0dc20de602f4a73e00986283a0ab4168a0a4014f608e4207e195e0cd6433b0ce78e5b0504832a816810f2a85d00e77243945db417710ea2076002f8219a50bf219a20be086f91d3f04a8089d1ce0031c21ba10d2406e13001062c0e6da1bd10d2c06e3300113fb19ad1cce02f4a1b850dc68692034b01ba00de81c270c71051003bea130caa9472fc0aac55520986303a0c9c04620334223fd0ec48dff0e21047202380665448b419642d1412a023cc43942ed433590c460c560637a1ba10d2406c306f3072d4673c14b4d6641490195e04c30a110cd64cd6072b438c2866c37cb0cd64df3267ac0c480cee03332377d0de08694034b0357c1afe06ea027d031bd0974060409991c980e30a6e20cffc2e5c3404177437cc8623031c21ba90d2c06f0032b066582002120138a68434021a821b81dde077c4347071d50bba1c79031c21ba50dd48694034b01b440de00cd64df32199919de2bba19ac9be6467706e20333471a00c7086e8437521a480d2c0da603780335938c28665434101a0c2c1418840bd286e1434901ba018de99ec35791bd937c506f419cf04004df68709018de856642b2a1ba1155c0692020721b840a9217a608008cd64e10a30dc0c380636437421ba90d240696034881b380acc8565455715c18200255bc327e8413113f052309130de6437a21a480d2c06cc037401b8cbb4419085f7c1a450d2a8692034b01ba030a818e20de806e4368b06cc436726fb50d2406960370837980dd46d1618de8cd643119abd8348a6ff834ac600031b4702838221c190ae0018e12aa886e842ab112786f321bd10d240696036601b8c0aca85560bd31b7f4ae0237990d2406cc02a3056682a495b28dfa9c04831002f9c17cc05664de89bed8311818840bd29bfa0370a1b8d0d240696037401bd0df3c33590bd286e3434b01bd0d5ec335937de862a03018159527fa1b3237da05560acb06cc436721a480d2c0de6037505700637c4790d77417a5357819ce0dc30cd64673a67b10d2406e10d1d017a50ccc912420830de6437a21a480d2c06e806ef01b8c238018e219ac86cc46cf21a481a5e0de603788339d0d04198a18ac062c378b049e09131b7e19cf040042b326efd082616540dc3040042b3215952064041302f4a227d0c060d3f494e8c6f8dc826ec10d2406a80ab79bac836601ba033d8103235dd0cd6437086e740acc86ce46cf21a581a5e06ea0378831bd0cca8666434101808d1d4100124cc041302f4a227d0d3c8d3f434b01a640d9c0dd702b2a180c637c3359328c193f0333218e118de8cee05f31abc86ef21bc10d2406960370837980dd46d1a18ac31be0c42054625290de6437a21a480d2c06e8037191018200a177119ae881f4cbf210b008540c3e0274228fc268c317cdb5c317c36d41b630bb5048142ee2317c0baa04a10cdb01344cf2c2e5858b4275909d28856112d040142ee2317c103e85f044f30186836aa0a574264050d84c782179139e183a080285dc42cd216650bfc1b490497210700af0154a0cfa335e0bd2862a18df0c6f466b218b018ac0ce7482085e9826185e98240a6cb4122c8711437c83a5c172e2ede08e42eba09028ebe4d9310fc82ee2335d0cd486684304018f80d10198208028df7070f023f911fe88de20730877113f048143b021d890df80dff03a681c40176c84a011fd0400453f9b048cbd8ce7833006688200a20d808ca8b9608830481471fa1c810df20df6038881c381cbe09164c8008fe881488ff8240a1244092a08ff45dba439470f4151435fc8561434681b3921fa6bc20aaa6bc609008cd642b0a1b310d2406a8036c8379809128ce74236819602d1c6bbccc7465eccc745ca42b0c6af0637c1001090089b6426c210d026841ed10f6c0f7607bb81ef10b0a0644034706b68333445582f4c13440e44075833cb0df60df50dde437821a480d2c06e10375018e118de8621300107e045bf8fbe8d658fd783090307c2f4c69483bec685c16fe1fc209a0136a08009282447ba672908b456ea1bec1d921d2e2ede2232141a0a4068020d240de603160ce7866b26ac819ce8de6437a21a480d2c0dde03718651c332c33590c54068202f4a6a78332c25b84cf412d820742e3c67b433590dc20de634550400424021144114c13ea0ccc998009f5157919ad0e9f437c8755888d86e18240212608fa4353d23448699030101bc8332c15c40ae0164a19ac86a443532353d0d240696034c81b840dd406f20d0f0665866b268b934ae877103c401f9034ee853108cc21aa11aae8692034c837780dec0665432a1a4b8bdc899e84ef069d03482199a09008cd64d2c069643482066542810140c34c00ce746f321a480d4806c606c781ba008f48a67424685ff851bc335919dc06780533a1b291a5e0dd62ffb065434851a2820311a4c033321bc51a5e0d66349d040042402114408a411ea13bc40620c44136613bc692619ce858533d904c30d1b812a0d21c2ed9176e85d42fa71a3e0332a1bc51a5e0d6620310503032a068e90d24671619ac86e106f31a0b8ab0a1ba90d2c06b220310400424021144114c13e20c86660a336889de0266243f8ab0c6828673c4314388c33590d608d664349034bc1bcc06f1033326854332c277826641a08194c11bf0c6b0cd64677031fc328e18d60b7805bd1fad0641333318d842ea12bf866b21aa91aae8696034c81b8c0dec11610bd306664332a190c194c17a60d2406940cff235fc145e045809f10b9e0d0106540ccb0480435401b0ccf4439380e5809e60a1906f9072f053d887e0e5e866b21aa11aae8692034c81ba01bbc06f608e88c6f8cd98cd6866b219e40cf0499230cc12260cca912418df09d642742183062f41484ccec24dc0d0c658e0d0431be09008cd6434e0363c0dd0089e444fa299d18de8937034310d0866b235d81bcc65d61bcc339e0c4a6732250631be0c1017c20c7094a809b1048046ef24a090d2404582ff706a411ef0692034e089e866b21aa11aae8692034c837780dec06664332a1900194e339e0d281a960e600a3f0a7b09de335f06e806ef018e119dc199a0b0a66b6173c439209988cd6435821ac91acc8692034b034bc1bcc06ea0378831bd0c7086664332a1a088c4c33590d860de60282a1950673c22b8117c19830f45040145bf06360103e845e05cf18ef834a06b1866b215540ac286cc436721a480d2c0de603750339d0c5831be0c88066644fb2377d0d2835fe0802842c021509d78311863883d021620cba41a486bf419040a3013e632e0339e209686ea434b01ac8266418b485bc100511fc88ff446f1010825101205127e08fe470f21bf00e9a0b970bb50480466b2189019ce8de6437b21a480d320d6f06ab8122510ec0519135f0cd6467303bbc0f20156143f921ba9327e869602a401b382b341ba93266869606539588830105e98200237790de086f1434901a581a5e646e080086e843752375d0d240696034c81a440d5006ce069f991785fb05f0866b21ba10dd48692034b037980de0112319cf06ea434b01b38bb8455bc44f434fc227423780894128e322406654333219540c8405e94370a1a480d985dc20d2206a8034f03678081c956f02b2a108844f432b8332c37790de28692069781b841b3c5d720b6a5d36090290fb437e0387811fc84a0049f82ed90a7a8e9e46ff8731849f853d82ee215a90c1215b231ca10061fac85b11faf0481437c237dd0df206fc038683a5c0e2608ff4bf68bb7847fa4448872410050b8608ff447f22ed9083c047642d4856a841b0107426ec335d0e228712437c837d81cbc0e970397014f5176c8d1614af048146fba1bf00e2617d321c917e30a090480466b214480fba868e14cf04014240a17102fee18c7103f11262f3317ad4be621c350df207112fa7043c0312862ed0968180d44cf2299887fc10013126089f4533018e10dd098900dd5070d470f21c410df206fc06ff83a7c0e9a07622f6704004617060343126089f444f221d8313086920358013390984040e4c2c21a4d119e0523034a01b102834100109008691035405d40207410010d38869e434901a580d2206b22f9d0400434881b84081c97990222044e5223c227a0878062509b5069c434f234fd0d240696034c81b841bcc06b206eb857002f32099e4ba4a31bd099c85f4030205e982920ce78737239bd0e7086f9037e01bf81d3e074d03b097b384678148c282430b82b1c16247df41039088a227a0878136a0d5086aa434901a580d6006e30bcc899e820021039215297bd0d2306f42b81069c469f21a481a5e0de6036505700533c4740637c2478533c1810637c1a450d2a8698434901a580d3206b0037401bd00dc8099e4ae0017a50be818e2080086e1437221a480d32069c034c05dc444fc10013048089f421d010390d228695434c21a480d2c0699037401bd00dc815c02203069c4ba4a1a480c4244d208008cd642f3030dc0c380636437421ba91bae8692034b01a640d2206b2069f81039133c8412113f061c0c6d04b4021c85ba44cf4133921fc18da0bb88dfe4bf6237fc0c300c2f075305f0825a84d8862b05e98341050683128161431c45f94bfd41aa0244c335918ec063c0a0b05c40240a1be11bee86f9037e01c340e2610e4447fa124c48b41be11bee86f9037e03af82b164392185c3c5a2aa21b0e185c1fb60d8686c4434901a500d6006e20bcc84ce8348a1a550d240696035201aa88fbc1af80d8604f20a090b9e122d08ef0a0d17ab080111b50d6106fc21c5040e426104ce8240a4391176e86fc074ba1d311c9c06f906fb0279c0e2207160ac10245908c624ba0d2408762ca7111e0d650425081d047c4ada8d668200212b0095c17551e7f05dc42e102edd2b168c2f030c05f082e20118047fc1a442ad2103a0d5086aa434901a580d6006950267210010982108b02f4a5574207419702f8423dd08f884682b6906112bfb0699037205e9825a040e866b230dc0c3831ba0d500d4e0adb88f782002120114fc0a7f02a081dc40f100f9e03cd23ef90fc284a802b121b310d9c8692034b01aa00db2069e0244a227908d0049c0b4106a448931758844fa4485088a5dc617cc18e20874103a0800856642b2a5d710a900558205906ce06eb815990aca8c6f45f38180c2f4c30b8218010c3031b24a7083ec44c52e4a5d620acc8565454782abc2f4c184c0c2017a62d3035da0c4a043c044fa13652d401a7608861226087804a8113f078c03ba044c43e0418b83dec1a711a7e8692034c837981bae57d20ada2bda2c7e858404ef010050bb896c6429f015080a860bdf03b901e241e9c0f9f03f301fa017ac05ec0b6e83cd92e38169a1edd05450adea15992b8091e50d9906920d51088e113d06e14371a1b910d240696034c81a700d54069820fb09a60b81232d80cba170f029ea39790e6286f906ff81d241d3c0b9e2d1f04f007bf25c0c173c113307dfa2b591cdc8e6f437c81bf00e925a42183c5b9e2ce28ebe475fa1d810df20df6037e01c701cac072903b201cc00a7a84f007bf213240950050e42330223c2da0889e445701a79224411e20d64911e113f0480427803df921800489422481494209e862e0876869c845f023fd0e1c8e1e46fb01bf00e2c0729075781d900e60053d4b662325c173c068044db89fe862f8325c173c06804497215e431445a38173c040142ee25ab112ae04b00258812c80ed40eff03d283d3c1ebe07b202f68579511dc164e437e01c940e60053d4b380317c2c9213c6080296a1475f23afd0df20df6037c01c580e52081f42319657864b9696834a06b882672339d23ca1ac20efa87824254160b894186a88349069c837e07518871219a10df80cb6032e83a580e9a0bae0bb505dc45eb819342d120b9e2d010401475f23afd0df20df6037c01ca4103e84632bf7040142ee219a921740bf60b3a0207d08c609fe439521bf00eca1a020df086f903b18680864b86688200a177112be04b00259059390df80730029ea13c00f42965f475f21be41cac15d9432e850c8b2ca19742bb28c97037c81ca027ec19a5183c44c6125c8837064b89fe834901a7044fc16345abc317c125c887f162d070c03960285d0a18865d08eb0cd7462f8383c0e48074d03ad022580bb484ec43450c5e8200a12050bb896354258012c82ba295e542ce023b8aef410050bb895f3429f015080a86077203c483d381f3e07e603f402f580bd809df0afe03cd9095005880b100582c7b7458510ec08761437e01bf80e600738029ea15a809e00fbf48998f7e862f8325c173c066a487221bf01cde075602b506198312810f0113e869c469fa1a480d3206e106f30375c2b800c6e431c218000c2817a62b3456c2097827fa0f6a84a82bef088e09130625021e04ac4577c570031c42e7821c88bb74af421bf00e98864d03b0037d8217407640d0110e4437e0325c87143cb9117c08ff4aeb24228387417100b843cde2bb286f9039403a5c2052575a1c2c0e56023a8a178200a177112be04b209f905fa107d04014240a177112be04b0025903d5d0cba050c472b21cb10df206fc039404391092613f2151c103a19ac868c210106921bdf0b0f03128151494a42338207419a10a1413fa08d0122608b211f21a5e353a08d408b621530aae081d068a175d048142e2056882b228c5f070f2387d0e2086fc037f037fc21c88eae03b1159b862f81c450df20e9703aa83af8176e86192b17048142e1815a91cdc8738437c81bf80e220e1f047fa23f9117c55f20c4a18e20c4a06ea0c710cd7433e066a834b01bc0332c3799136c86921adf06f8437c87288200a1be80e52081f441b820d827e4237c48b41ba431c44a0c31c42fbd0dca86e6434901a501bcc06e922e509b6434b06b9845f111382402253c094c12260e1a86f91cad104a11fd0400466b235d80dc205e9483f8187824a4139a19ac8c37030e06358321059484b7899e83752448847b41b441b7c05ca15df05cc122d0643025c12a18884063888188dde892e08f6834901ac02674100109008cd64a89214b414be15190a942205808680435021b03bbc080615364a9e2177417cc062025770cd6494321a481bbc06664677128c8a9484a190d240d5e0358035bc0dd00dde026d018d50ccc928a4320935882ee929088cc21aa11aae8692034c81ba01bbc06f603332335925788c3706770339d0b0a40fe080084ad025701da42330862e086486a9820025431080a080f02f001790a17c335929c614ee0a7c853750c38061e02ef017840c6a9467437421ba90d2406960353023dd08f888af289d04004240210d4086c0eef02018203825c4142f462b8449490bc100109008cd6461b85375086a043602018203825c4121d285f0400453f0101808100bbf02f1937e82002469011ee847c4a5e222bc25c41467462b8482c081c842302120108024c48ca60a5fa53210d240d760a6204e5866b237780ccc8cee26010cd6435a03798133e862419cf0635437521a5889cc100119ac94854a530529c271412510673a511d18fe138342088105028a606b403708267d20fe09b6431aa40c035c4516c240433592534149a433c81350234a86b4434901b181bbc0a3744f786668240233592714147e434901aa00d680d760370837bc0912899f42f4a41fc0a4a0499049b01890139c8ce743028d0f8a2ea51e02714147e4349051390c40519a19ac8d8f06ef0299d0ccc852623130400466b219e428cc86920376037780ccc89ef05f301925251408b60a33a482c242e8420081d143c26cb0480466b21aa01bcc144e4244a339d0bba0499239b04804a2d248e891743359271412510673a511d18fe144e43490363c23e20a6742929298824021aa01aec06e10244a41fc0a4a476e0ccc8dde46efa1bc10d240694034b01aa01bdc06c909110a67820023359101e04080a18a30dc0c380635437521a580d4c50c22348046911ef040049fd229f8284a13654256812b80f5c13cd49ea140f82002120119ac840a021a810d81dde048302f4a4690239a06e14371a11f10d2406960350037780de806664673a16409b3c100119ac93654256012b4095c07ae09e6a4f610a4c13e049ff8199919dc0ce748f29300866b237790d240de603118ce7820024df9095804ad025701da40f5c13cd49ea04f610a4c13ed434912538240233591bcc0ce749f1019991bbe9282434a012381bdc4d3a19ac8cee095c12bc839421ca50df20df603888397c20a8489e14ce8d8f4349035d8948c120119ac852c0246828d808f893a90d49048049df819991bbc86f2434901a640d500d7606a78122511ee8525024c84e3824023359275e047c435221a990d2406960354035d81bcc06c90244a149409c8923014cf0cd649c184e490a5809ef09d2a1a481aec0de608b884e48240233590d4806c60374023dd146e93940673a379d0dec8694034c835dc1aae04e3424c848983168189431ac335927140ce74293018b414ce84e448da8d8f8240237990dec8692034c8363c1aae4d4219ac8640033c0190426ae117608008480466b24d99102c0435021b03bbc090605e948d2047340dc286e3423e21a480d2c06a006ef01bd00ccc8ce743200190422ec4d7008008cd6420721a4523028692061b818700dd018d60800854003f2016149a6c12e84cf412010d4086a1434901a500d5006c80244a1494533c188c67b433592674066646ef21bc10de28692034b034bc1bcc06c90375035980c708c6f481f8339d0cf2122914cf0480466b24bec2620132c434901a900dd008f7481f8339d0dec869906ab922e8240233590d500d7606f30122519ce85250316840fd0dd286ea46eb21a500d2c0d2f06c701a980d6406ca047ba11f114ce849904f781399133c89a7146f0480466b24c010d240de60673a1498207e86ea46eb21a581a5e06a60365011f1091a299e0d4806ec023e2116408b0192619ac8cef0677018e10dd2869403688574824021ba91bae8696034c81a981a7e047c4246089f82002430c2074100114fe054003170223c18de90340b0305dd02ef02ef8177e05e0093c04620230208f7423e211a4080084804207210d4086c048308e684b250c86064208df211751bcc86920d410cd64333237790de08692034b037980dd40ce7431012bc837c21be41d2e411e0c5c18d60ccc91cd23cf11e519cf06ea434b01ac84cf41a50377435391a5e0d66133d089f4368a1a5034ec1c450e2686f9037e01d100e8444ca0e228713437c81bf00e88074202c70599833322fbd1bbe86940dcd06991baf113a1baf092e122d0be6031112478240246c0244c2c3c0c42056648838638834a06d1831704e4831711c98350037782396199a2514121723930cd64316841fd218e339e1aec06e1083f84e6834906e886ef21bc90d24069903540353c9364120119ac8513028a84e4820021201102e045102290243c0f200f26240706920354119888ca84688233011f2080084150209811f1223e227e0bea0be703332449031c41995181c8dde43490dcf837d237d870bc35391a5e0d66099d06920d61066642fb099e834906a4845b01168324c1ac04cf41084272414980c5a06354374237590d240d2f035401b282330299e0ccc899f46ef21a4835a424590a7a90e60e230cd646af8379c19ce851a028c04ba866b21aa11aae8692034c81ba01bbc06f6031aa19990c5a067819cf08cf09130916440fa1c4d0df837de09c2133a0d281b361a3e14f61b3e869906b3899e88da0d768240214940a58048942470cf6862b8485d1bbc869206bb01304272c33590cca866643028329809ca8d7646bba1a480d2811f146f39189866b21a450d2a8692034b0377823e286f4231911a411ed11f94301019951bbc86f2434901a640d500d4f23ef119508d10466047bc339d194c343e0934299e081c88ce091306e806ef018d50c04199619ac91e4031aa18080c5406654673a37790d24379a19ac86e8437521a480d2c0de603780339d194c19960932139a19ac8691434aa1a480d2c06e806ef01bd00c6a866543410ce78673a1a6437b414980c5a47260c84064308bb04e646bb235dd0d2406940374037780dc40635433322f982f4c335917cc0c7f0673a14980c5a0635427321ba10d2435da0d2406e8031701618637c33590d5086aa46aba1a480d2c06990374037780dc606f622ed04d4133f1188462b833590d4886a646a7a1a480d2c069906f301ba80de446360900894e02528489866b21aa11aae8692034c81ba01bbc06f6031aa19950ccc8ca606770ce783522449d1a9e9170434c82f980de4199a19ac8691434aa1a610d240696034c81ba01bbc06f40372019990bd28be6063f818d50c5a339e19ac86a443532353d0d240696034c81b841bcc06ea0379017a50c6a86664316831fc673c12010d480dde047ba1999129c06420244a17a50d5486960dc705dc42fe113d8617018587efc1fa40ef807fe07b301f740ffa079507efa44d47c744488375416d40acc86cc46cf21a481a5e06e10378817a50c84199a0bfc1a020d240691081d06991a7f0400434a81ac82116103a0b1244c60dc217a6185c44c60b1c166220d01075083ea1a711a7e8692034c81b841bcc0dd7215905e9434906e1831aa43f43784190033341a58353412a00b12227a0d4c86960d3d0596488c0ddf83490dde86ef21a48361c1a506d7c33dc66bc313c34041a580d64133a0e26245a0df8387a204208ff44f3813f4232c1c450df20e9702e68bb78637a15950dd486960d9d0692034b01b840dd4103d0bd3099e431c21ac90d2c1baa205c245a09028cd7438981cc00e9a10e4448b22ed909440cff0a7b056542672367d0d32359e0d2406b406bb0267c273443890df843921a2c14f60df2397a0df81d360e9a0d1f176f05dc43a881d800be086684304066a858b0bb7820021201081c848942110129844f415182bb4100109008434021a844d82402335919ce86f6434c8355c10ee12260d280d7709c906e3434b06f4837c8e9783270784866b21a45217a41d619ac86a8483421a48186e061c203305dc42fc02fdc33541498272440fc18de908442970379d0dea86940697835dc1adc40be207e422608e00a560947040048018480866b21a711a7e8692034c81ad01aec06e106f30375c207e108e0847a17a00ce210954297104b82e40595884821894133e088f031704e683170636831710848200210280ef442260980133a1bec1ca619ac9084430e041fd2082339e19ac86364637a30dc0d1a339e19ac861c20b304004240241ac081c8444044f2413c129e122619ac8691434aa1a610d240696034c81ba00de806e420bd048048268413c244c33590d5086aa46aba1a480d2c0699037401b8c0dec103f0673a1a3420820c6f462b85e9824023ffc1f5c1226111e227a090284a90255091682402411466b41298088c227a129e0438113f062e18df0e1e437e01d341a3e2eda0c9817c20ce4122609008cd644878ce783468188031c41a300c5a31be0c4218e211fc88ff42390118440fc18b8111e063642c121ba10d24369a0a92159a0d241b660d281ba6133e13920df21c460bd2840e437221a6434c4124c5dbc188431b41be40df806f8070f0207d08e423fa08028df7070f0207d08e223fa1b4c86920da106f90df106e80c6d0616133d051814cf040146fb8387811fc88ff42388118040fc14980c5a273a08028df7072701ca8103e89e7023004fc8200212010f90040e4244a1a550d2c1aaa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20016 24111 == pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20016 24111 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b126 : CertH5.Sinz.extAssign p w 126 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b28 b32 b38 b39 b45 b49 b56 b72 b84 b96 b103 b126
