import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738238467)) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 117108525670533) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (leaf 12550660251))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (leaf 33538124898317))) (.fork (.fork (leaf 59927477723179) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55530505150469))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388872717) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 121509793849485)) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (leaf 61029271330891))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 122609439695047)) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 51133264076821) (leaf 64327135043605)))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 134705007206597)) (.fork (leaf 121510330671253) (leaf 134705007206549))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 1777753)) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 48934106505241) (leaf 123709622509781)) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 1826911)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (.fork (leaf 140202699514015) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 15772475619))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 1925227)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 70926084186217) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (leaf 136905641238713))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816747) (leaf 16846315739)) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139105067245789) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243725)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4227353) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4358455)) (.fork (leaf 4243773) (leaf 4211007))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4276567))) (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4292991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4473225) (leaf 4424077))) (.fork (.fork (leaf 4489613) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4489631) (leaf 4456871))) (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4489647))) (.fork (.fork (leaf 4555183) (leaf 4473267)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4407751) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4407759))) (.fork (.fork (leaf 4456911) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (leaf 4407767))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4473319) (.fork (leaf 4407791) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (.fork (leaf 109960827043856) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 1794067)) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (leaf 1990819))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 123156845821996)) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (.fork (leaf 11543666732) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 123157382692916)) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 123157516910646) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (.fork (leaf 13423304776) (leaf 1794107)) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 1794115)) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 15034179680)) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe38bb425b01d080ee8079903d121e940f52e036090c8fff1c58a119c091c0e7f03b981e1d0f14078e701b0486432c23ffc70c8851b028e014740a3c074c03a701df80f3607d303ea01f640fb487dc03ee83efc0fc0048c032d8e2600faea7d268eb0adf02780327c0b820cff18cda145c711c9037561b06f59c460895c3b44e1d04a46b88802cf2c8b828c814680f9487c05176a7aa40d4286a3434181a181abc06951c3ba11ec11fe040b426104fd824024e1d08e4570624e886c8434081a300d5006b402a1218c408c0b86942cf2d5095dc29f59263284f2044f07b59c13a16e470c0874170450fff1c2c21d440eb0875b075f017046f3c1d521ffe385043c421e2c0f1e05c103c221839094cde701ffe384a43f421fb01fbce0361ffe382e1c22a18dc701a1ff21ffe383f03fd01f9c6f3c05c00fe138171c070ded07062b79e42eea19610c240613030a01ff8177e05e20278361f82780da010b821fd21ffe061103f503ff80ff6b79e02e087f29c0a0e08d0fd40ffe7007382043cf01ea9bcd4e0750f02078f70070fff1c0c81ff00fcee00e702c8ebe701907ed701b380d431bb80c87ff810d81cfc074103aba1d680ebc04f06d010fff1c01a1d440f02079e03f281f9d0fd407ed6f99379942890152c6f3437e343c58121909e035694305849d10d9086c9436521b310a32051a034081a0c0d0a068803bda1de50d2406a0035a01ac00d3006db03438a2242404bc02090eb7d7424c01d6c0eb832d94278014640a34074b43a4ab57493a4df1c6fa6861118260edf9be5adf3d6d4a84f10edb37cc43ff0c1303b8c13c1b15c3ffc0ff4076e4278b7c287ff8de706f8207fa02780cf21ab4cdee10c2204f01ab4a49d10a32051a03e82b5743e3cded06f6a8fde6f3b37b36f4b07e26f3b05de432ca2b7c63369c9b437021b840e60379d431e018f40ffc26b5027835699bd081fc40fe804f06bbd379e43ff013c1b4b413c1af3c13c1b3b41fdc09e0da9609e0de0209e005dd432c23ffc6f00378b1bc6218440c240613030a01d6c0f16dd7a6f14d5a60feeda961ffe37875bc2078887ff8de0d0ff68cff6eff0fff1bbfa33fdba8c1e99712c1001090e8fff1b90a16586ed084170236811b8092a049603c421e2c0f1807901ab4a18380f088517093a2dda40b341d86096adafa0bba865847ff8dd0c6d4a375843090184c0c28075b03ef01fac0ffc0bbf02f10d87c3fd410016ad2b753420b03afdb53c3ffc6e9e07fd03f436af82ef2da0117bc14c4439821b840dc0059903fa2c6f53936059a0ee305de432ca3ffc0bda05ee0308818580c2e0663033201d700bd6066003fdad5a50c12060e0243a1fc90c160517093a21b210d9686cc434081a180d1006ae035681a1c0b340edf425ab6fc82ef219651ffe36e342f6817b80c220616030b8198c0cc8075c03c6017ac0cc007fb5ab4a18246e1a060e0fe505170243a182c24e8a94a036421b2d0d988edf434081a180d1004b502d101ab80d5a068710090dbdd0dca06f503932116820021b900e2a0e5f03988726c0cae865642bd231fc0c8c0c9e42b001f1d0a0604194a2081094081695614ac105de5b528db4517bc0ebf03c801ff82988b569439821b840dc036a003b8adb4915be1c9b6337060e0fe904004243a3ffc6d6884170236811b8092a078843c58d5a50c1c07845b5001d850b4404b5028b849d16d6a077b5664a1b940e160731122ba54cd2ada90e25abac9ea1ffe36ab03fd01fa06ad2860e07ff81fc10a2ec7320800b680420b0cb650c1c05176d070fff03ab01e180fea87f96d010fff1b4d21d480f0407e847ef364a9b4c21ff94a54da296bce85dd432c23ffc0c240613030a01d6c0f1607de05df817886c281fea1ffe3681028b8da0c6c5607fa18e607f083ad8c7303aa41e2d4a54d9d90eaa078503d001f940fcc07f603fc0d5a50c1cc9060bbab663425b812e00974074003b901e740f4807a8149c83cf90a2e33c159e1014680f2e87954d5184d282eea19616c9485e8032f01d740f1a07e103f70d9400fe6a7c1028b816640b780b7f1291a12d44edc1dc215be0cff02e08c66d5a42359c60db04865b15a1020086e043803a681d400eb23569430701d4d6c6c0cff02e0849d10d9086810346022f8653e1cf60b2c0631067f8170462089274436421a040d18359c022f306d82eea19616bf685e703090184c0c28078903ef01fac177e05e21b0a01fc519fe05c118cda145c6b380ede42cf0b59d0c8cb5b219fe35fd422e812d40b32060e028b818cd444286d04368a1b490b720681034181a140d0006a903510135509aca55c13462b6d876f2166d3c14d7d10efa07d503eb0d5a50c1c33c30fb135e6456f8d7a06bce85dd42a8015440804040502f0017900c1cd63e0814060e6ad335de42050d5a50a2e1274436421a040d24a8726bb88a9f655b35aa5aec81f8d96fccef10bba855002a8815480aa604020202817800bc80cff02e08d6ad0b3435c842a50145d9e0c73b50a2435c402cf1db9824323ffc0cf4053e053f848090c601336036ca1b7108c08461434081a2008840692035f01b140d3404904d9ea2bfd095005c642d30480994f876a82eead5a50aa0055102a90154c080a05e403f1a33fc0b82319b5acd81da9096a895e0b34359142a00ced8678287b742a5015f40b3c2c39480105170e9533c183f1ad6200ed485171a23a480957421b6608ba059b0243215c90d7086b9435d21af129c08681034181a140d100696069f01b380db2069e034701b480d4812020230211850c6c9233186386cc00884061d0e22a7659a8a0d4546ac68467073f01dd186c417751ffe3552425b812e00974074003b901e680f3a07a003d121e940f522939079f2cee83b1417791ffe354742f701d680f1407fb476fad520529a1fca15becefe1ffe354303ab81e1d63a4d4e10eaa078503f301fe40edab53942dc8cbad15beccde529abfca090cb5264234011a4091a077d03c001e380808048a03b02d4a50b7205c1196e07839a938c2e83c1c166d50bcd4646a36351f456f8d4815b841dc60b78cbae0bbcb33545ef0cefc3b8c9d010b341cf60b72351643af32ec9094b4c5822eb50f82002121d0828049803a132fa820023ffc6976867802a0048090db286db434081a140d4006b8034201b2869cc84170233839f80ee8078843c601e40096a34f442dc817044442ccd269ce07844ac18940424f404d5426b21de52f9a077b43bbab89809e6c7ea0b32b7a269c8a9394e690fff1a6b81fec0ffa075703c381e880fd007f503f82d3610b72cd3258a2c732096a1b0a1a6621d340ea0075503ad01d7822c4075342e0b39d82ef2d31d0bdc078a18fa87f29a610d31116fcccd263da8fde666b077d03c001e140f1c078342e0816893c7cd2d908ce078503c50145da23c1001090e8fff1a452105c08d808de024a812581cfc077403c421e300f2004b51a3a812190f0885a202e08d2650a240519028d01ded0ef29ea912088a55195d433fc26ca348b0ac701779599286e5039101cc448ae953353a785d6559802f7e59941cae0cb28fff1a41a198c0ff68517059fb46e9a3e21d540f4007e603fc8d1d4666e3f7e68f4051768dd059613a00d1c8677ab47442de212994a286695959c3ffc0f44a93902d10f3e9a348d1990ee4079a03d2b43b820301d340eb4d0ee68c4878003eb01fb1a1dccf8068be878a67bf05de432ca3ffc688eb3ae430a818580c2e0618033201fed096a0cff02de01fc9090eb3574e4da1b810dc886e1037281c900dea845a67a433df1a21212d80e82cefa1ffe343b43a681e680faa07db43f1342a87ff8d0c00ffa075703d101f9c0fd02c4559d722b7c0b72ceee096a3429454f81d400f3a0fde19f4b3ae82ef219656818863c031e818f80ebc07a903f68ceb919fe05b91499ad0680b781fd2393686e0437081c800e6014c4432a214640a34057603e921f253d522411644d3404420381020675c8cff02dc89e3c41f41d4e0bbab3ec42a80154419fe0b7f19fe09e3c3f1c16640b780570435c21aed29c08681034301a580d2a33f00d9eabb8827a04aa11ebc86264fb333e814a40cbad0b78cf860bba8adf19f0a12dc097004ba0d54b3c1999aa16e59d743ffc0812040a03b981df40f00078743c70ceb9096a0cff02dc89e3d34fc3ffc0b2c274019e6a2cfc3c3c2cfc1ffe07a203f38c12d622c3ffc0a34051903e2aa2907cf41f559204146415be05c16399059a65bd079e5c4b19a563d70b7e5fa52c6263990cff02e08145c3552b20e0a80120258e621b650a32068103e621a810a8484a41ffe339c473f01d040e9a075003aa81d5d0eb4075e03a9a9d0119fe05c102cb016684f201cf60800848742ef23ffc66962e25199a2cde5082e046c0236811b811bc0495024b01e210f180790067f81704529632f9597d81688599286e50ade01c2c0e44072b039881ded0a32156d13a78bdf87ff8cdd10fd087ec07ef32ac82ef219651ffe334f430a818580c2e06180331819900ff68cff02e08a52c1dbe84b502d10cd5d3936a0790ade01b890f7a87d04371813cc08b40535038104ed99a801ecd187c2e8603dea13cc3d6a9a8a09e8c6c20cb2b34c4330b32d999bb32d824323ffc08ce04680234811ac0ee6077d03c001e140f0e878a03c701e0d19fe05c11291a58dd096a059660cf0fff192007f5975a2ff287ff81fc10fc807f207ef81e100fe8cb7e52960fff1991a1f580fb687e203b4acbad444205c1636905de432ca3ffc661e8bde031e018f40ffa8771467f888840fe885c118cda726d2b7806e043e921b840a32675a1ffe330719792cbb4444207e81622a170197a43ffc65f607e803b72b1154442212c437aa1b940dc81c9b02e031bb825ab2f983ae32d983b081dc40ed632eb456fb24098cda84e568ec3ffc0edc876103b883b7c4a4685c1109481f900fe407d807ef83cfc0ea632df427881db1096a0b7f4a470b7f5fa529450cd2b29e8243211a008d2a4ee08008fff020a81058086c0e7f03a701d610eb60ebe075f82dfc09e032b742cb0cb210b36cae2090c875458b7a145c5a3a8519028d01d2d0e92a95412808b5803d521202175f2671945649cd039f4a514334a329e42de1a709955a1d480f00078203f603f780fc88b7e5d69329e4233839fc0efa078503c501e380f068b7e067f8b49c0ec0b0704f2104004243ac87864ec846c046f01254092c078c03c801e11517c0761425a816880b82051714b789a480eeea69d03bb233fc5af01302193d81ded0a6a0a9e4296072080e4407310a99a9d3c912cc9e00ef2864659971e8b56aead5e82ef2196519fe325f430a818580c2e06180331819900eb807f242e08a2f81dbe84b502d10c980638484f303dea145d4b7c145d912c1001090eb243421d810f0087a0497024c03afc0ea885c1145f01cf960e004b5028b8a5bc4d240747534e811910dda8ddf437081b980e360733039399d9991fa1fe41fbe85c15fe505de432ca2dfc63682f0a58dea18f00c7a063e03fa294800ee29c9b43702145c0dc207200398053110ca88519028d015d80fa487c957482ebe8e4da1b910dca296f134901ef5258067460cf0053e053f8150024049336036ca1b690db68681034181a140d3a06a00368034fc0d9431f843c601e400f0885c1129001d85096a30ca14b78940409ac84d54ac181ddd0ef6ae260d9481de50a6a25560eed31f503aa02dfd8f6c121d0b8231ed424c01d701d7e319b4d922d1d98da0c6d973643ffc0ff607fd03ac01e1c0f1007a303f401fd463968540090121b650db68681034281a800d7006ca18e722b7c63a09f9652808560c0b7217cd58f731bb42dc9f9687ff8b7a03f84b4758cdcb1156386851716310b4750b72215e1146a9b482e031bf828b89a4863601ece588a8adf63772ff258cd87f487ff81fec0ffa07f518c487f083fb81fe57f943ffc0fb68fbe03f130c68243ac6b1273a8491239104004a58a1bb50ddc86e1037181bcc0e360dff0f58a15180a9013a80270a106508921e722251065947ff8c6250c6e066203af03afc0f1c079003d481f800fda07fe03feac1300ee285a2025aa73e87ff8c1b86304851b03a701df852181f6a0bba865847ff8c5bd0bd005e9032f01d741d7c078d03c781f840ff884f018b9212d582e433fc5a42278f0ee10fff18b4a1d6c0f1607de148607fa87ff8c4110cf0054002a0848090db286db434081a140d2406a0034201b2862ac874d074f03bf8618c1f6e0bbab10a58910c4d4629e84b7025c04d2989f0c4fc24e8314902432a86d8a3410d84e80a881617104004243ab92d08761b24180081199886c1d452abc1528096a313a43a8a7998ef7a1b945cda8436073fb10d8233839f80ee80781186c849d058a21302093d05a500eee84d6426aa560c0ef6ae2603bca14d427941dda0a98054918860c45908ce0e7e03c0849d024f4077754a5813cc3b0cc4510ea2954a0800848752aba10d80876043c073fb07994a5873e83a101dd12a943ffc0eae075803c381e200f44c206616c04f002002121d1ffe30e7421b010ec08780497073f81d080ea207585878215280a96294b039f2c3b4231ca52c0e7cb00108c706ed46efa1b840dcc07330393a11e87ff8c30c61c2078703c401e898414121d61908467024a81dd00f02057d186ba12d452961d8619fe05171864a14640a342d1f03bda1de50ec2ad5d093a07f705ba21dde5accb5e2599477be618ca4320b2ea53a0efa079a03eaaff287ff8101c08100e7e03a681d5d4ab084b51836a145c0b34c19e0b34254d60db0fff04ef015300a9a05491856210d81cfc074d12ab875782002121d1ffe308b423381250092a077403c081e21081c0492028b877bd60021365037281bb00e4c05db54a581d8509e604f403bba1dd90afa0c3e02260ba1908c4860902c8057987ff8c1d0610a874203cd0955c3d143ffc6100075803ed81f9d82441001090eb076421d810f0092e075114a581cf96002118a5fe487d54aa50fff073f81df42caa1e1e0b44073e60db059e60ad076203b501cf40ec00770076f2ff282432c17908d00469024681e340808048a150b8760982da1d745a421dc2090caff2421b810e026f21cf61ffe07fa03fe01d5c0f0e07a203ed01f9c167c076e4278a94b87ff813c0529455ce1ffe05171817219e0240486d9436da1a040d0a06a0034201b2824e8294b03b72b1441ffe1def57fe0c0040dca06f51096049e80f7684f3278b0fff14a581db91ffe3024428c814681f3c87c554522c4f97fe0c0046038301d42a7084b1279677be51f2a3fe08008fff02a6813d009e607b143dda30f85d0c8609093a21b210d0206a0035401ad0600a07c55639815e50af4856c02b0041984bf814905b829e0809a506ed46ef21b840dca0733589d06e0437221b9d0dc206e5037401c4c0e6007350396a8b197e923f7d5fb4059e1738a1c910e4c8727437081b940dcc06e0039481c541bbe294b03b6a12d419fe1def4ac70152408cca6b408cb2fd842d12fd39738a1c910dc206e00e4d8a52c3b6c121d0cb2af0a451f814800a4407d857a8a16580b2e059a03b4a12d40a2e2fa44e4da10c80dc486e3037d81c085f522fb5493a2b2f50a32051a03e5ab5743e0cb2f50a920519028d01f2d0f82add103db2116809d484ed431504d18901218c4597aa501028c87cb82d28be7d0cf02c3a14322f7297bca182419fe2f7242a4813cc3bde87b6437281c9828d005dc57be0be310dc207130398015e90b52195e0bbc86e0038f01ca4474685a4038a21c590dc606e6039081cc8557e065653a7849d43e5c16ac0b54155e0caf2f744279813d00f6caedd0f5d05a5067f87ea4527804664232a1ed9087c0517161d07ed10834056009cf01eb9187c2e864304849d10c1a057a436421b290e2a8681034281b940d6e06be035e81c980ab8057b02ee217102c1cbcd10cf0053e053f8150024049336036ca1b6d0d020685035001a100d941274129281da5096a05a20d910b4743bde86e5038782a7909e804f303d7279e03db433fc0a2e294a03b4a12d40b442d6617890b4743bde86e5038782a7909e804f303d721ed9187c2692493a218340d9086ca434081a140d3606a8035a01adc0d7c06d0036e81a600db6b5ee0a32051a03e5a1f055aba127414da24354ac1cb9b05e0c859e14a59562976a8145c5296076c425a8bb7177dc120108f2047b0248255854464948d5dc20486467f8adb90a32051a03e721f115ac029541176a7aa40d40aebe4340811c411fe047206af8124108168a5f02650150909f4141e09e804f303d821ee5187cba1a24e88cff16b206ca90dca072b0398aa1d828b8b4845218aeb5067f8b4750a32051a15e38bb0844ae076743b3290010dca072b16e88563858321d9624e8a78f03b3ab5743b34121952a822ed4f5481a850d468683034303579431c15393cd410010bbc8fff02aa015540aae07d603f301fa10fc8ae6c028b8a52c0ed6973b025a833fc5d1e07b842798adb50a32051a03e6a1f0d5aba1274157586ca90dca07150391011f40aee848043298237c5af4b9dc56dc84f407afa30f85d0c860902bba6cac38ac196144ac25100900084250c6486a04350a18980d020683065fa1b200d52052852470519028d01f350f86ad5d093a2dd18243a19650b8405c34fd7054e3d33067802a0048090db286db434081a140d4006840365017790cb2ae4b430a818580c301274093d05a502b0604d6426aa1ef50fa087c744bf013185c4c053503d9a13c80a5410a409c105de432cab8ed0c7a0c7e093a049e82d281583026aa3df90fa497cd0263081e13358531224e82e27093d05a502b0604d6426aa5f345c4c2e2914a584b000ed8876b03b3a1d995a4093cb3c8704b5095eabb882de1f9693d085dd8200217791ffe0418025d812f0097a04be03a181dd40f3807a103d1a1e9c0f56041202f60b8350b722e0f02e0884a479fc18380b823cfe090cadea493a2182c0d9086c9436521b310d020683034281a200d2406a0035701ac00d30068716f58b7210a240519028d01e610f2ca8890240211e408f604904ab08149409a4850509fb059656232de642cb2b12826aa5a514b8cb7210a24054902a50152c0a880519028d01e610f2ca8ad16e881e5152960763508e8116809d48701437081c9108f42978098e25100808013550a8486a0429201a04a3c433fc5b8089de02788aee1096a1d8e0b36a52a0a48770652960763425a8ac350a8a0547027a013cc0f248794428b8b64558741b2a437281c200e16073116d18195d0a02060903cb294400a480542452f01e6155a0ab765b3e865202878aafc3cc419650cac8647032301908423a07964332a14900c980798452f0131c08fa9d925b1ead680e631e784304849d10cae8656436421b250d9486cb432381a040d060685034301a800d6806b0036d81ab42404aa3a0c68aa0942941158828c814680ef6877956ae849d04aa8a5010351248080d0a06d25369051716b3a146848ae86e558772c340f8d068749c319a5828c814680f9cad5d0f8906984b9c96a8886aa9b4836421b250d9486cc434081a0c0d0a0688034901a800d6006980343a9fa8289015280a32051a03e521f015a6e860d093a21b210d988681034401a300d2406ae036a81a1c5a78278f0ed129f8023e81900270ea4f709fd278f03b428bb50d4086a2434081a140d1406c803470118108fa12d009c3aa57009941152090ca94b4234011a40808048a542f0517588710375771078103c5a94b82002121d1ffe2cbd421d810f0087a049703a101d440eb0840d0208833fc0b3c0658432cab3850c12158e4394a1cad0dc206e5037481bb40e480730039a810d1096a0464427a0176d0bb884f303a2a17340e8e920012880842544ac1202035021a850d0206830364036f80d522923429e014a0197e8cde0313019c90cca86472a950659566821ca50e54872b437081b8c0dca0730038e01cd40cac86574ef1019080cca86730b29294b039f212d426ca2cc8122ba1b943d6642b60bbc8642032202f7d382a86e50a99a5d650c0c157c42d48577832ca3ffc59608cff033f019f00f4407db03f3819950e6a86e503722c758243a196558f6ac8a1646a14800a4207d502498b29452961da639368432025a81b810dc4953c437081b8c0c8e070d037881bec0e1419d0427981ed9592007cb452f0131c257650d20c9a064e0268120382cf09e6852b290020bba84b7025c01e6859082c830ec505a258f9059e13cd0ae750b342b77094ea13c83c9c12d4ae043ffc0f4407db03f383ffc58d41c9b14a5876e8389a1c590dc206e6039481ccc0e64065654f68657837221b9d0dca06e8039a81cb43bba158e5785048647ff814640a340f9e43e2a940452a816a81176a1a8d0d0c047d034a81201589a847129e30519028d255488b2a90e8eee9def832c23ffc0a3407c55176a4040197e86482d6d0fff149507f094a5a167819fe2c3b437281cac58562bed52af1e992bd90631450f06e503958563960cc1b940e56b0ae0bba86584309818500f1607a603f582efc0bc4b0960a941037522ba54cd0dee86e84f23057d02cd0afd04ea492674304814f814fe2c0103de2b0644ff0955e4f34040042ef274c82bd8a11d0372884790e2a0e3e039101cac0e4886e1038b81c6c0af8253c02bba10b80ad4056b020ca16914aeca7cd0d18868d434081a0c0d5406ac09442357809d0847202610131ccebc1b410da88681034401a000d2c0690366b05dd432c217a00c700639031d814680a3207c843e8a9f000b342bd8434021a115786868103428297c0d1806984ecb23b015e721a310d1a8681034181a581abe0d5e1444a5648230a6cd5088006974205a1a0c0d60957e3bb215d713b3256393cfc9ecd271c1b810dc886e74a9e21b840dca06e8039801cd40e5a5d6e0bbaab9d15b722a7c0aa0055102a90154c1d3e0eff03cf01f4c0fd204020202817800bc804f015cf01da9363407e342cc9ced834081ae00b7815ce0b3473b60bba84b6025b812e00e80077203cc81e740f4829484d8d01d8909e2059e121721b9448ae9533428b831fc0c8e04d2435021a850d448681034181a140d2c0d5f036c81b780d6a120203210a7e40f2e8644244b059a028b813490d4086a2434081a140d2c068e366104f002002177952ca2b2342aa015540aac055703a801e000fd6041002098ad050b2c242e437281c540e4405990243a19650fc8857743048a2c80ed6a9b0108e85a80423c86654392217440dc206f3038d8840c0b22849a433a81724153c84a20b5b2b2c1291a66940b78065943f221678485c86e5037501c540e4423a8421a2145c52de07b8422d07fcd2d40211d216306091593090b90dca071502bba741859f81dad527a48aa080085de553b212ec097804bd025f01d040ee607a60209017b0561a8596059f81d8d527a91ca526491ca0c1c0f3f42d10a5283b1c90b90dca06f2038401c2c1cbe073115820a59c79fc121d0a2e2aef490121b650db68681034281a800d0806ca093a049e84a02079443cc214d455dc850e4257012b4f0bca52d576c14d490d41d8d55ccaaaa0d248695434081a180d007b5a0cb2aa8803ca2aafc0f30aad0156ea182454fc195e0cb08659512b08474559806655567219982ef8861b0342818c90db6443e0c9805370a1f05dd534285ea832ca1b2141f2868103500842409ac8792426101e590a54129150878501826384aec556a04d552808a55044ac06a0434081a953034182424e88656436421b2d0c8e0681034301a800d6806ad54f7065955452182424e88656432ba1b210d9286cb432381a040d060686035001ad00d6006ad154701e51293215494399a7dcd0dc20535039203279528217720cb2aa7b03cc2193153f4a53c0f288659422d08cad0a6a0539029c011f854f81c6c13a821908423a19963de07d5e098e0a5e0284213494a54150a52e82a1942cb090b90dca06e4037501bf00e16072b03988166854ce87534d8d073d94ab81e0c0fe2076c428b8a9510c621202436ca1b6d0d020685035001a100d94127a03dca97e108b48ae254a214a014ee294c82be81219090eaa1d14d808474423ca987439221c9d0dc206e6037981c5c0e360e5e06ef815f0425007b94fb48944025482a2503e7286e0153c852302a1214c45456128602482126c093491284256817482ca483e52e84841a024d810d5421c44a208fa0a5e134d0131c0900938742a1213e89a1c84754c44121908d00469090129eb14af29f7828b84de009008460434921a510d020685034501b200db206d2093a0a51d293412190bba865842a1214c40a6425484248232fd0be2044402e2840350940a54a0b0928893a352521286905bb4f3d075303c181fc452941db208c284604819011000884089e20eb05de51d506598d8d01d4c0f0607f1028b885c953c68b3f423b299114ef01ee553ba269c52df29da4d9581cac0e62a6224d3829a5090109a480f60a9ce437281c3c0e74242e4cde89f454ddc1cc4167e065854d80a6ed0d90a7d14340818740da00cbf422d084790c6a8cde039221884436c86e13d5729b4436921a140d4416940ac18a4c03e7418d50c6c861b030e97958243a1c350e229417437081ba00de6072802ee2176d0b92578e0bbc8659436ca1b6d4a020681034281f390d4006d00365014d409ac84d54d87094f40f6087c442950a61454f487a50b4215d7037281cc45310269c14b908a243dcc1824bae41cac0e625d720e1a870e4387a2d7c0dc206e3037281c780e4207310323016900caa90aa432ba19300bf05a8615be059952e1296e5239296809ad27cf52cf269e490121b650db68681034281a81140495e93e7416f00c1c948e0e98079b03ea0a5780faea7d202de252382cf295a93c48bdf922e28f10eef490b90dca072b122ba54cd423a5d660d6886b5434081a140d008c324d38a472391619620b369dc64d40948e0b3428b253a51274949c8f3e8349265c93f4c1a694a928688036e1202832ca17200b9227a80ccb04f14e99045a526b04814922a92e83a001e900f50060e52690b3f08cb05bc3eb3273e0ee3274c059f8763829a84f283e24121908d004691218076087ff8a4900edc859b028b816f12834117539a419610a848532065fa18780c6492d520cb06584f4f894400c6c86354814018905222902a0334895b48c0c1961197ea4ff2af128bd1485295610a9c9fe21ffe28f342a4815285164076e547c8a3fd0dda86e10394a6b08232a119951a8a6b4437aa4878ac741c4d0e2a86e1037281bcc1bbca352518a065847ff8a2f80edca8ce4394a1cad0dc206e5037681bd451a884f3027a01eed0f62a2561288030f80c6486261084a48000d42a535465fa1a0c0a5006a9089a92d482002121d08ca8466422c8115c8eac563847468713438b21b840dcc0733039907774bae43ffc0a9c1def437281bd44258076e42cd247f837021b9d0dc206e8038981cb40bbc958e02bca15e90ad655d20b3494820bbc958e0eee8564ca9e49404901411c808e2040b42482132814be1387427d0542893a2182c0d9086c9436521b310d020683034281a200d2406a0035a01ac00d3006db03438480851120480423d811e42ac210404269214940a0c150a090c847202388102d092084ca09ad213ec2694a1ec4ff4874d03be81f5409e0a1d60f3407a0067f89fdd4ecc854a3cf50487432ca145c4ff484990290014880fbc07e1067f8a14050b21dee4ac721ca50dc20724501904f30f6d06950240211ec08f2040b4248213080a4a0542428204fd837021b9d0dc206e8038981cb42b1c057a455f1e5b82ef215280a9826af0ef7a1b940e0607261415a182424e886c8434081a484eba8713438a21c590dc206e3037301c780e52072103990195d0cac85c702ae8191016be0bdf42d2019340b5a87cb446f9d1a940607dfd2b1c0713438a21c590dc206e3037301c780e420732032ba19590bbc85c702ae8191016be0bdf42d20181c0c0a064d02d6a13ac0f9688df13b4211f42548120208008729439621b840dcc07130390038fc0b8e055d05af89fad0af085a402c6815b00b5a93bf4fcf0cff13fba15293ce4121d0cb2a4b142e1017710e488726437081b940dc00729038a9f7f82ec215382ebc1a494eaa1a520b8e055d02c421c610e32871a437081b8c0dca071e039481c500e441dca0af50658435c2478035d412190cb0851c051f246d830707d78364253b036549d583a9c1b650db486db434081a0c0d0a06a0069f81b2809ac84d5493c89e1c266c18383f9c1a810d4286a3434081a0c0d0c0680034b0357c1abc069512b22957cb7641a010d048684434081a0c0d0a0692035701ac00d3012ad4ac904874399a1cdd0dc206e8039201bdc8ce41304098056620dca785609089753090b1def43729e9982a5040dd3d3286f7437281ba00e561533522ba1cdcbacc12d42bd886e5037201c540e561c9b2c61064402108b5e82eea10ac0998057242fa05ea93ae2145c0c1c04e213a921b410da286d2436a21a040d0606850344034f80d3c06a203481e7b828b818380b78244a11dda15d50d0211530340250e83db01ee83d32797226b6121a0a168d5f435821a040d0606b4036d133082ce1e9282eea19610bcc06120309849043de418393a041a040d0a06d248cd05dd4f3106588ab194ba82ef219102afa2d7a4a40923c436421b290d988681034281a200d18069803439b35830707e483ac81d74cc5c17790cb2863c031e818f80f5207ed139981fd10c1c05bc44430487537429c690e268715437081b940de006f30391837780e4c27231368a12690a9a4e8a08008487424889ba510bc210e4231215340948177219fe2712536f89c18203694b3037281c8935b4121d4e0a84ad02570176d0e4c8727437281b980e620ddf0232a152432ac1001090e849a4379a1bd10dea86e1037181b940dd606ed039201bc40dc805db42ee29bb508180431042f084390af08462427a26e38200223f9083285b623571e7111fd26dc42a6815140a9226e04dc50586089914c44a1507308a6221cc50dca072629710487536921b810dc206ed039001199239084a4025085ae867fa6c3820021c4d0e288715437081b8c0dca072106ef0119508cca0a242120108c5af4406d0dca07150391084510a8826ba4a5ca52cd35b41195080094e842c8252982e494d2830486548200215e90af284243ce7158e474705de437021b9d2a7886e1037401c4c0e5a158e02bd215e50abc060617bf045a08b28465934da16f03c1c7a7d2a0c9480960495c82eec959534ac2978098e054242938149096dc33fc4d2085bc0faf0c3e1132063692fba16584d1485bc0fe312aa427a255d82de017754d068bbe12fda13244a6a13560bbaa64f12b6817a909ac84d5436421b250d948681034181a140d2406b4035f01b400d1606ab035301af44bf6a0f948398131c42ac041c020f01308107e17cd03d82135c090087c442950995918bc059a024321db109e811f2054f214b80b2e7ae20cb091c943192189c09ca057b1295854282f80991c09ac84c303e221468480086e52c170658435021a850d4486a3434081a0c0d0a0686034001a280d2c06a5035501b200db206a9036681b780d6a06d2034a897ed0b34076c530301f390a32261f42640102d0988061b03192189809ca0cbf42a12156c0cd017d64c38861a030e1477832c218c90c4206260313832fd0ccc1c15491281b9421548c7f12a40891c0f6084d709c4a13d0272804534a500129ca2dc1961098e0a5e02a1297f4197e9402431304444319440400a504d0e0f72a5f802cd076c82799f8e8243219610b7807f109bc0968c3d1225b84bbd01ec14ba486a0435121a8d0d020685034301a580d9006d9035a81b480d2a1076031b218d5205425a7065fa1db10ce20461423021509093c158d4efe938582eea135909aa9693089e025f80be604c303e72102d0c6c97cd03e221320085206d2429501ee50d0a04f2029a81a50231a0480446f81918281417750cb0a56d02f52135909aa86c8434081ad00da00636431aa93dc0ed8a5a748ac213951e2c1ee509e60c3e0cef07b082eea2ef84b0806354a7301b410da286d2512b089900d020683034281ee50f608d3e036401a780d4404f2026b213552d281b19129e81f390ed897cd03e2214d40a5467560bba8bfe026aa1a810d448681034281b200da414ae2f2b05dd45ff01800099814e60a70015c9107e102e0d0094e6499421a0417fc421a0bba86a0435121a040d0a06c80369046e82f5416f03f9c120113fc847902929034823909ff8265011eca7c485703d9414680a3207c64d8d8f9f867f816792a9414a82186790e2d2815831eff24004e9901b940e2a072b45d31534437281b91294410788db4945c32c412190cb0853c0298814c809209c89197f063648140186c0c3a55e22b341776080085de455f8158017be8419422d94b5835021a890d020685035281aa80d9006d90369089449c7419a82c1c13e427ac46ac89fc1c5429408c1220ec115209aaa4f709ad0cff11a524f5829e24a78cd2891fd240486d9436e21a040d10068c034d1b35834b21a692d220681034401b400db852ee0d68a2540d6b24fd4205a1a890d488685034401a380d784eaa21f419ab49bc078c03c78480a0db296a60db706db4342977c826b2135549ee868e434281ae8bb8411853cdc11820cb0a4a9428909369197c078d03b8213c40a32051a03e8a1f213eb624e30f45a102d0d4691f948170680434224ad10d020685023c81a480d30212d206904f012682165849a224d343b981e01080c16680ed092d60b343b7a0bba86585263218480c260789076f218cd0da0911c48d90486432c292dd0a3a051e03be014640a3407ca43e027aa43eb6040b423d813289c3c92bc48c40519028d01d9d42681d9a3bd295d72b1d04864234011a408d416380b1d952e922ca165924fc12190cb08542452f814c009208cbf42e29182924da13c40ee00ede48e10486524a211a008d2048e03c481e34b2541961491c2484465f01dc10a2e908a0bba865843090184c1dbc8633436821a040d00051748d9247142a0092010b3c918e48e086584cd2891d10d02068c036806cd50c6c869a4b488187488a41a580db28efa0b3c3cfe48de059e47a5059e1231a46289bd87ad836921b510d0a0688034a01a41232c79c031ac1211489e121636121f5e47768681034001a580db21202477d1ea909c085620205c8e8448aa90de0e5607312bdb077c03ea01f701f7e07684278a44c8230a11810836464e48861f590faf06b8435da1af10d020686034401a01085c121d0a2e243f4372a3ff839581cc42a66958e032ba56bd0c9a064c3be7242f43c001e240f1a076042788145d080c166ccefc145d212c1c3c0e4c10ad42eda121d0cb29b3e4868219d89edc90690ee084f102cd08eed0d020680034b08ec0366a92a2364105dd432c290310c240613076f213c442bc059a0c670696434c21a040d0a06a02d4504f0480504864242a1211084c04290f6aa1355093823c70d4523d103b5a3fd8243a1bd40e4c5d9e3f2c207902eea1d9547b484f80efe08d640ece85350fad88fac090892b4034aa102d0d0c06a32b03047711f2a10a43daa84d5423892a08205a1a012bd88681037281a800e0a070b026aa13dc098c143a0ecc95ec432301b940e560731032ba56383eb21db23f2c059a0f3c878c047769e6c0c7a01a043c780680477d06850347045e83348542834921a550d020686034001a8cac1c1961366a997424630486434601a4808c284604242a12110938041b0213012a083ac1a490d288681034281a580d1c6cd60c8a06432eab040042ef215500aaa05780fc9057a51780579820021779097604bc025e812f80ee6079b03d301ea80824076342788145c4708854502a387e584714a07911ab81e5109e41e4a0f2ca38603ca21668f25c138846984d163f2c236b11bb277f040f2235903ca21e610a6a0a9e4386a1b840e0214d3243b0796499528dbc0f289f6b446f88d2c280414e4367c86e50384132982a188d380f2c9dfc11ab81e490a5610d0437281c2c46b207984287211dc090892b4034aa43acac1c5aa03d5284c612fe04d648c7a4d5c0d408472034087b3c0d0067220a54079242cd1e308e01070882002177908ba22211195212f0097a077303cd81e980f54040f079fa16880a2e04f00fcb08cd509e60794502b206f9198214640a340798509a0796903c81e51465685350ade0798822d203c919121e000f12078d03c1a16880a2e04f04203040042ef288e04624855502ab01f500fd6173b028b813c03f2c23140ffc23138279881e43dc48b6d0a24054911712168844ae8c2a0d9006a22d2915344a5001b940dc80715117981001090e86594e77253a10ba405d10332a1730093486f3437081bac0dda04664232a52c4f4741001420aa23d3e53040042ef215acae1c135509ac84ca026595618200217793f00958e02b5815b02bba15ea0fae07f10278014640a3407ce509a07c4828b813c044fca27f03eb81fc4451007b9427987e5822ca1a770d95211680dca06fc038588a80451a22b8435021a8d0d020686034b01a5409088485423b886840f9c8479023d8563508e0102e080084d54b4a013180f9c853510d0a7fad085806e1020ca1bcc0df20701039981cec40ee844702772852108c8862b0b8e052b50a7c12190d008684495a21a040d0a0477034901a800d68069810d0813550f9c85060242a11e40a84849d2b1b06c8434081a480d406c8241f6843240f29202436ca1b6d0d020685035001a100d9449ea0b44570244f2a27b513407d78fcb289a03f8c899d09e604f41124089c10b2c2271103ca26b8e5487d7913621ed50f5aa25623d3226a113407b99134079e03d841688e54c6c680fae07f144c7177a2fa3048748b2853a10ba405d108f9081c12e70049a503c855502cac1ee634ee726e0da086d2434081a140d007a6e0bba8658461f018740c3604d7065fa17a909924eda42bc46ea0cb08c3e03192189820ca8cbf4ae4a13040a50057e137f05cb02c30112021ca1e740af105dd432c218e00c7607ee03f9a1688365c851202a4813c00a32051a03e8a1f21433217de03df21ed144449c9b4be706e48fd4943082eea17790cb0865947ff82b7c42e08637031c018e40c74063b032f032f80eba0ebe03c681e3c0f5407e103f701fe01ffc05e3032e01ff1096a21e844ef015340a9204f4095621ed116fe051710cc85f780fa287c84d9521b941c7c0722039882cfc423a0646032aa195d2154864e0326017e00b48169f0ccb05a13cb905170278033fc16fe217250cc085780b3221d550bd8860d0ac80574435c21aed0d020686034001a54d37c2cfc34ee1c01437281c2c0e62219103e8a86d42568211d108f21c910dc20717038d886e00800956942b1815a00816841a0fb2010650af821125081819310db414d80a6e21b0090f0487423b886b50a6c0537108e884792da2434e090e847a023e08474423c87244370844a10922172249a621931089411680a6a129e0ff5a54150dc2064c0b911128852f2171828c814680fa287c850af016644314047d10bea29780908a17d4349214f8ee6c85ec43068479081a2149408e21de313fd0484495a01a550d0c06a3035da174824226ab4284c1a590d308681034281a800d7006840a9f07af0205c59d4f594131c969417750cb0a12943090184c0eb2078902780145c0b320633436821b490d020685034001a500d745f920da09e800da52159087fa14f4944413003d748a7e09ad05dd4264813200bd4a0f308af86c8826384d58376a377d0dc206e6039981c403bba2a7a090e86594eee82a790a56052c024d219950ba8062b0258219dd09dc93c8028694bf87ff814640a340f9e43e2a5aa03d521dfc0b4a21a8d0d0c069533910471090b04874259812c424d483e8facc1001090e845a0a3d011912da20420024d21065085c840e28e01966090e8733439ba1b840dd00724037b8176d3d5c1772298894b6203704004216010b4288c190c8e7c100110bc437a41e07d5e0d2a06a4364104d5426b241cc099283ce08cc91a23e53045902e905928243211a008d2046b03c501e38b1bc116905541664cc5c1b210d988681034401a800d0e43f60bba84c002609022822d082a841ca86e1037001bcc0e24071b039981cec414a828208008487437681c600e700464422401128089620714217010b4419e8734439b21cdd0dc606e6037401c080dfc06f73e3b048742ef21965416a05da42e8817480cca849a437a21bd50dec86e3037281b980e04072b037f0136409d884ea42c7018a80a860bdf48851ef1832ca17540b9405850332a16490a72062b038ea13b90dd01c120e4e9f194373011201bbe1192090e865942ea9ec38200252a0243c116841340464422407c683e32176a0800848742ef219650dda86ee46efa1b840dc606e6037981ca40e6606f8038c81ce40e4e05da42e90174409348665429681128239ca073023b016a017be84194874018a8133c81d63e9e81be0a6a143e0dfa07013d6d06fd038095758885030fc2c4c469c200456f03e7412190bba90ff495201a140d3006b5036901211090a847a0ce1a12410d008687424e81a040d100542435001b3009aa84d6426481394a2e410010bbca03a1010212ec097804bd025f01dd40f3807a703d582df819fe15ec437281c203ef82042422d1f6a8ade07d3c0f308794428c814d409d490a23fd704004243a10ec0878043d024b81d701d7e202305bf07d3c0e8ea02c027984648376a377d0dc206e6038d81ccc0e4e19d90fa7874782a68401933a811920bbc86595002a17b80c2a0616030c019900f180cff02e08803d09e61f4f0f7b0b9f0f5ba15a8cdfc7d3c0f7a84e20fc681ecd339886e503720726c3d6a4ff2080085de4ff0a15540aac078203eb03f7819fe05c10fa781ee109e6045a0ade01f350a3205350243a7fad0dc206f3038d851e80b249722207b0487437681c340e480464454f217710bb684a40aaa103d8243a7f09092a0790067f9fd1822d011950dda8ddf437081b980e2e071b039981c9c0af867663f821f4f03bba7e340eec9fc9428c856f03bdc4c082b78077b429a82a790a541f5b0ef31fbd4279813d03e9e1f8d0f590cff02e0819653f441fb6433107df8d8f47ea408ca8400422b810650dc086e7437081ba00e260724039687aa8fc041bb51bbc86e1037281b800e5207152c611c9b437021b910dc206e5038681c900e6006f50fcb87d78bb4c7df8a62448090db286db434081a140d2406a003421b208a501eb2861f0130009ac86a04350a1a8d0d020683034301a940d520695026c113b82e095c48ac71dc0828d07d6c3e4c151c0a9204f403c921300231e88df0239014003cb410010bbc87344c73a1b8c097804bd0381185f895204858fa7879482ef219650c5a06010fac150582e382dfc39dc90264fa427d50f8cc67410a3407c14239013088c7c1664d83c19cc3164121d0bb893f33ca50400422b81164083291a93dcb0486495201211090a847a020f011c0f03c1001090e85de43168171c16fe1dd90aeb8177127e61e51020ca1c910e4e84570216010b80dc206e6072f0377c08c8844a024d244a10ba40544029d016552ec686010c59048742ee2453d0e488727437081b980de60ddf0232a119908aa444a09b2049a429c04ea82251f14820021c913de086e10216107282002121d0ba405d10f86a1269085a44ae090e85de432ca112c0894049a4379a1bd10dea86f6437ba1b840dc606e5037301ba00e300702039581bf80e6e04d90332a13b10b1c062a05efa1588187e161e090e87244393a1b840dcc06f306ef811910894049a429c11288243a1b810dc886e1037281bb40e300724037a81269089405cb08fb211910b1e176a0d465a52090c8429023c013550920922b0d4105dd434921a550d020686034001b200d46040b426b213550982565e0b9605ca024d219950a70110d0883112882cc015982ba426f908381376223a13a60b7c40ea09b213aa0dda90233d6305c8382b1ead0cb304874e77253a10b9240f639dc946e29d105d230c705900bb705dd434021a1d0d020688035001b3009ac84d5426194c6836821b490d020685036401a8893d4121d0cb286f50393040dd0b8405c30baf040042bd215e5157c53fe0b20044c42120578826aa1328ab8c17750d008687434081a200d4006d0036604c6c26b41a040d0a0680034a01a88d9045594b3541b94ef7c43dcf08c49c4240012020bbd176e8232a217c20cc59dc20042e7cabcc1b200db253320838042708170696434c21a690d020685034401a800da006ca036e1e61830912e38901018d50c6c85dd49b41357839a9e538200217790af2857a42b6015ac0abc16980833100639e510390bb7071b438e21b840dc60724039a13ed887b81181090c9032044f0781824e810813c1505de439581cc42a66958e032684a4832bc1b650db486db434081a0c0d0a069d0350034fc0d0806ca093a1b258f11a48090db286db436e21a040d0a0688034601a100d3404614f0a04608c7a0118508c09e1d093a05de8bcdc1b290d988685034401a600d0e78520bb6949309d507153ba704864220821fc9c141181090c9032044f0781824e8128608bfa40c42484138c2a144d5c248412190d9486cc434281a200d3006870248240c4205c12a09a6c1b210d9486cc434081a140d100692034c01a1cce4417790cb2864403211221838a95d982e3815740bb8857a48f9872682d00575c39e49dd9037281c54ee047768242c19650cae8656432111e182390480832ca19f80cf8199627921a4e0dc8917d437281bd40e6a163d215b040042ae815dd0ad4056c085811a1831aa1a040d9c18a20bbc85c702ae815e12742056a05efa16900bee16b212fe1376080085de42bd215e50abc0abe0b120bdf8e76a14480b141d2a4304812190cb0851a028c81f090f989d70434081a280d2c0d5f036081b380db21d99065fa75e50da686d4434301a200d6c0690080821181366004a908a90486432c219680a601bb00ec08763808c084544255012a0e9fc12190d1c868f434281a180d2806b602a121494092084790240213e8b5bc19610c5c1d0c0338011812e4e868d422114f4832c232fd0c3a0634431426cc114bc068f48c010108243217790cb08fff034601a480d4006b4035f01b140da0046142302110808fa0480423a057b10dca072b039701cc43a741b30024821edd095404a90808015090b8c04fa027e02bfd09a4862e0263074fc197e86da434181ac00a128647032a2191017be856b031506088324016d50ce486c343428dbf834ba72050d060530032401ac00a8484fa0a1304874372245f50dca05d2037a870552a90126a0b14051a028c81f090f989d09031b218d50c3a1d19434081a480d40140d426b213f008fa1202090c8658434501a580d821c764dd8019c00a601d0c0b93a12200a4a59fe090c84544254166d824321b410da486d3436a21a040d0a0686034401a280d2c0694035101ad80d2004d6423026cc008a884a802548120109f8150a0dea0726039a861c4856c2cfca78412191ffe1ca54e53873690cf41202436ca1a040d7c06c50e54213d01ebc8c3e0bad21605127c05a50b8d04864e542117409e812a847af230f8395806364aaba1b410da286d24369a10f808880681034181a140d0c069606bf01ae80d6c04904bad214c40b880b3f0856a1b940dc81cb74e4d815c83f1c145c393e054248bf014a009b605dc4a3b21c9d089a06e62ced060e03f1a1688d9744d94d96471e43b5416e43940522e3920076a4e4e81f8d0b78060e360f060e08ad9358856f81688e4d456f820041965392a16750a368522ca384100108660432020ca522cda14117438f285b90e4422b7ca45c18d529fc18da0b8a19ae0fc68571435d21a140d1c14c224b706e5382b0658434ba1a690d06068806cf01b7036c632fe0a2e1c650e2187e3832c232fd376006d9436d21a040d0606d006cf018a031ac15a8173e05db439221b840e2e071b296f0486430704d610d7086b9435d21af129c08681034181a140d10068a034b034f80d9c06d9034f035f80d1c06b5036901a90240404604230a48cc3660058a0db18110808a8862842549af382432196115be1b9502c501678382812020dfea19680ccc061d0e0aa1b943862049042210171490a4196108f41c20023021a310d1a868f434081a0c0d0c06c10363835f80d6c1bff457fa19a8a1f4121909541bff4360a1b0d0d020685035a01af80da00d9f36c712090cb30486436ca1b690d020683034601a2c0d840460491986cc008a884a8025503d790f6e84f20dffa1b940e4c119a367d1533432385b5824321961376007b74df4032fd0db286da434081a0c0d18068b03610118108a884a80255057b10b6a86e503239533866f06f7d0c12158e4b4081cad1ebc86e502791b3e82432121d378204904253814cc37ac86e5037a97648a99a191c08f405ce02daa1b050d888681034401a440d2406b40358812110900854242dd86d2008ea84fa028487cc82432110808c2868d4347a1a0c0d0c0d7e035b016010b88093f0856a15090dca05300da407cc8243219613660868c4346a1a3d0d208681034181a180d1006a5036c835f80d6c06d4065fa18980a64063442a12444428ec8450024821108127e1602090e8658434b21a5d0d32869a434081a0c0d0c0688034601ad00d7c06d0034581b081b3c06a7036e011812466120202268135c0b14059e0db1832fd19bc1b6742a28151c260e9028430486dad0dca06f5039305ae00bb695de23a7072b0398854cd3698195e367c86e5039585638dadc19610cb4061d057fa18d10cd4062842730542824321961197e8cde0d9f21b940e5607310a99a195d0c8e1b4c022a212a0095416d60bbc93be426386d0c3e6417790e5607310a99a195d0c9a40be0dc8917d4372817442d704342090c851a028c81f090f9884854242211c48964121908c084614220011089c14121920644d6e26ca15c00aeca1b940dea674a09ac9b0e093c86c6496046c6426b414642d281d2e0a3216940f9704d54d8904d68a6221dc52a161cc6098457060b4463de0bba84614ac30560c2cd4841c05df04c58242212150852041e081705dd461f0130426cc18ce2cd017760f3207d334e105dd4d76a15400aa2055303e9815d50d708681036081b64240404f0032c246b129c0861d065fa19c019be16c235e004d54b7584cd828a01458099a69c60bba8fff0d38212dc097004b9025d01dc80f32079a03d001e890f4a07a902f08179435a489de0d6ba1500358813ec2cdf04d4435126b340d0a11e7271b1aac03b1213c4358804d4435121a910d0a0688034701b480d7804614a6a06368243219e4240486d9436d21b710d020683034401a300d7006d006cf01a6808c2846042baa110815fc04904319a1144206418a221d21a4a096a1aa14289014680a32079543cba13c009a886a04a1486a18d4f21504212e480a0cb084f0026a21a810d4286a2435221a040d060685034401b641abc06d6036901af00c6c863542baa30f80c3a055803c8a32fd19bc06710b7b02cfc34f00640067f82dfc282e0a9e4291814a80a2e04fe0f2b051827b506e0437221b840dca0724037a9769826284d482781a6e8ce184858243269a508d00469024716488d1a8679033c61a600cd2866680aea857442ad12468243217750cb0851d051f019743486057542ba21568348c86810368018d90c6a94d942ff01b250d988683034401aac1b3c06870314244e0205c17750d0006c8338305dd435c21ae90d788681034281a200d9006d20352017a90c6a8bfe028b84d582eea19e40cf605400d0c05de00bd49a1f435c21aed0d788681034301a200d00069503520135509ac84cc0205a1078242c17750aea857442ad015a40c00134f081705dd45df0186c0ab219f202baa1ae10d7286ba435e21a040d060685034401a001a7c06c1036401b380dae068906bf01b480d480633426aa5a4c09ac913c093c81928099a84c10cd8a18a10852042b02c585b482baa1ae10d748681034281a000d9c068e03690118508c086334220054c0205c15648af41775335486b84a4906ba82789648859f851b40bb8943042e4942e832ca2cfcce9c510427ec1cc032ac2cfca5344664376c51e8a0841c98bb4c67303d9c121d0cb28a3f02900a9e838005a790a56044909c304844242a121908e2047222370486423e111882f5215a4205c164521141c6e0cb08659430c81874197e8cde0a0f25a590cca854302eb01908337412190c36101e4850a24f8222c592c384c637ccd1c17750aea857442ac81568cc6c53b90c3a66820bba98d20bbc05ea832c21a112ae494e6434281888a79417750cb086b8435d253810d020685036401b640da40636430d81874a6b415980aca408a090c8fff02030101c08100436021b810e00874048f073f01d040e9a075003aa81d5d0eb4075e02008100c0912048b02781970830e859d065fc1a040db2480a0a2e05dd4c9e219e0240486d9436da1a040d0a068c034e81a800d7006be036801b28213a04d5426b21cf5098c04b50c9f817a909920bfe03000132c0e8c863343a5213cc0a6a0519059f811683280075342ba216e4328c0c3e0e8904da0262a13e0313e864c0a1195ec82e098f782eea17cc0be8160631c207534c7a042740e7a84b508b10649d2ef4138b05bf033fc0c360636436921a140d4404d6426181d210a3463de0bba86584c75833fc322e86a0435121a040d0a06c8036c81b480bd48636431aa18888c9410010bba84d5426b213180b8218f742a2014680a32074843a5225fc098e04cb03a221d190bd486c8434081b400c6a8621022d013b90e028702437081b8c0dda06e20adf14308ae004d942bb4406e0d18868e434821a040d0a0688036401a880da84db6271684f303a3249c4bb7410010e6a948a4372810cc086444fa31aa85bc02eea63640c6c915c4369217d08c7417750be405f3089285758c3001d1116fe631e0bba98ce42ff02ff885ac17750c6a94e00369215d10d0a060021cd0cff0c43262440c6a86d04368a1b490da686d4434081a0c0d0a0686034401acc0d90069e035101ad80d20176e026aa1359213a074642630132c098a873d49c581d2909f004b5029a82cfc08b405190c4fa337822664ff6283c86e508da01c140e1604f7020025c882cc6850e4a17010b008c88447083305dd432c22ff80c4404d5435021a890d020685036c81b48a5dc17750bd486c84364a1b290d968681034181a140d0c06a0035c01b401a7e06c2036d81b0009aa8636431aa61c0c37458f42edc19610ce0464a0cb085bc02baa1874197e9158066f81560099a85a3023e85b2838b81c6c0af8165209b4617a08b413aa0bba86584c1e261540c6c86354bd1018780ce04eb60bba865847ff81b410da286d2434081a0c0d0a0d7f036381b201afc06c6035101ae80bd484d5430002ff80ae8858c05cf21968187c4282090c85dd432c26005080c0437021d0123c0eba04030244860540c6c86354bd10187822b005ea436421b250d9486cb434081a0c0d0a06860350034fc0d6006db03568135509ac8cbf4266a25fc19be0671027a943582eea3ffc0da086d1436921a040d060685036401b180d4406ba02f5213550c0005724aada15602ea485280b8d05dd432c25f2c2fb48639031d05fb809aa84d64260030f80c6c86d0434081a000d82040b4214810ac2dac1a810d4686a4434081a180d100680034a81af00b78057442baa12150908883e0215040b84bf8149009ac958409fd05dd4be8818d90c6a85bc0bbc017a929b28bfe216905dd436825e1487841b94af6414640a343dfe090c86584234811a808d6048e03c6810102f5c86c84364a1b2924e20681034181a140d4006d0069f81ac00db604d5431b218d52f44061e0266a40b519be594e0bba85ea4bd121b410da48681034281b040d4404d545ff818002dac17750cb08636431aa187817fc0622245105dd42f525e140c6c8635430f012190bba865842f52188817fc04d5435021a890d020685036c81ad4197e851c028e8542836821b490d020685034001a8809aa84d6426612688351044f087fc18700982435e0d9086cc434081a200d4006b80343813550ae8953e254305dd4832817a90c6a84c92b0f0487459f8176d0ba205d20b5c049a8813257b10e4886e5037081cc40e6606564bac8657861f0aff82ef219650c88064205efa192c332c11f0ac4c121908100437021c81d640eba0744461f026f90d5086a9434081a0c0d9006d1091e0636824321b210d948681034281ad00d3046120ed685a20fc9110e24e916b8437281b900e0a070b038a81cac0e62172d0b89857643b6410010bbc855402aa81dad23ee1f92090c8696034e0124108f212b22e380a9e4243a19650a5a04a5233d06594386a1c450dc206e8039981ca00cca85cc0bb9040042ef21965296614a00b62219950b98052d02ee21c910e4a8727437081b8c0dcc06f8039c8377c094c956f0232a476524240bdf442f0267c09ee064d0a2116f1027801e5d2d1605350f2705dd425b812e0097404f02d1b047208170486432c215c90d7086b9435d21af129c08681034181a140d100cdf034b0357c0d64068e035a81a900920846042a12135909500529427c9653832ca17240bb887244392a1b840dc60733039c819950a5a06420ab790aa832ca47c82940066542e6014b40bb88a9e4392252040dc2070c0a7713dd0cb306482ca706a0435121a8d0d020685034301ab01abe06b5034a8594d0a848480427d04f5834b21a610d020685035001a100d945a520cca864202e405ac8243a1bd40e06049a429c01160276c1b9d23b42f7e2ca48538283d15b20bbb04d5489e15c1834b259750d02061b27bd05140b4484d3881424550b33419610d4086a2434081a141abe06d20a0705088221830f8aabc12190a8486b4435b21a040d0c06960347935b842f14c586ef8462859f944d834824be10d100622036a063583b1213cc3c9c196119be06700b6b04d549d584cd825b812e0269c1775097004b928050659459f851b4289a14a6486205dc82eea1a590d308681034281b400d94533a0a6a2a7a2bd893652bb505300a130487432ca1bd40e4c0735024d247282ecc1b84398416780f0684814b1c01a490d288695434081a140d0c06c8036901aecaac4121d2b9819660a2e0483488410d882a015c78b05058642bd886e502eea588d2c58547a0bbc958e0b14855d02bd414680ef084c322b3040049d0a56380ac0057942b6841982eea120d0d248695434081a180d9006a302f52583826b417750a9410374a1c21bd50d2486e503408463d0d9005ea42f80130c0ef08646215505dd42fe057e50a9410374a1c21bd50d248695437281a040d0c1505436081a8c0c8e15db09ab05de4af621b940e56073105efa53f42bde84834af1069283c1a19102b1c195e090e8659437a81c980e6a10ad42eda17200b92572a0ba6126a0d0206c102b3857142d9c12b824d42f7d0ac210660c0016ce0dca072b039895968243a19650e52872b437081b940e4806f5039a842b50bb685cb02e5042b824d413040c3817d62404950d0db306472a13158e0af30bdf42b094ff8265040b820024b8808640433083305dd423e812110d248695434081a180d0006c8035181355099404cb24ed048642eea19610a3a051e03a601f2908fa0484434921a550d02068603400357c0d9006a30284a53d90c9204ca24ed04c202618102d099817aa0bbc958e0a99a195d0af2857a4303017ec5efc4a502ef412190fae078303a984908239840b844f8460887386d2826aa132897244f24350c17752ae284d5426601359098617aa0bf0195e0e66859e0370947b82b505b8832c232fd22b04ffe09b213b2157e2f7e167c1dba26221776081684c209ad0641083d066e82ef219340cac86040a2105b34360a1a040d7015d22a8c84ca25e710a60bbd0b3f0ed905dd42618130881141cc90af486e60e2d0c3e031b255542c1453bc31b418d90b02915a0da306594379a1bdd0dc206e8039201cdc0bb685dc42e890c4833606558321066582e601678856c13550a2c0461426a2118108381385422084c582baa20fc26b417790dc086e7437081ba00e60072d094a065682d1101d8398854150c1e195a113e089e0c5105dd4a8e2547d0bfa0bff031aa1b410da4868103428357c0d2814f50283814643bd417750bd4943a0d9105dd428c81de92a2005ea436421b250d020683034901ac029ea14260996050a46afa1a040d2450e20b4406e5203705b142e685415215e176e0bbc872b039882f7d0cac85f70cab056c083306252325051903bd2132c09aa929f0907050c429e850a828a8507829e94388341835f82c0c1b6c65fc297c248451b42ee4536431ac1a010d088681034281b40266e18da167e146d0bb70680434221a040d0a06d0036d94da835c21ae90d020685036c81b48240418d60bba85754921857482f52188865fc2bf82bac1170275417790cb2863c031f05ae82f52188831ac17750cb086250311832fd205417aa099617aa0862164e0bbc94c10cb3044208c3063c031e8655832ca192c0ce604d109dd14ae197f0c9e0cab1134225105c90bb9057c0b2506e50e63056e031505938243a1284a2f4100108ca939e227f061d0c6d065946efa43050dcc066d21c306e00379900889fc02a7924c48710422b01b98a34c1ccd0e6e86e1037401bb40e4806f720310659429c819cc0ce804eb42eda4228380c1a040d0a06c80369018d90c6a861b269d0b7e0fc70733439aa1cdd0dc206e5037401bb40dc806f7278b07244393a1b840dcc06f306ef93c5839205dc82e8818ac2ca41a9409ae500a0cb086aa036c832fd0c4c053209d305dc42eda1720868c1c9d28cc86e6022b8377c232c2e7c0b7a176e0e488727437081b981bbe04654233211648ecc128c276a119a24c618ca090e86594332a14dc0ba206774a19a1cf10dc206e3037681b880de813b3093504874399a1cd50e6e86e1037281ba00dda06e4037b8119527664026090c8658428f04f6824323ffc173c84ab0a850681034904838243211a008d2120a08fa142608fa142e0cb28733039d93f4880da44a49fe4377d218286e602e410e183709128834081a0c28448d5e0292811c427ec1b94a0d412190d2c0d5f09ad0490832ca1c3c0e6a13df153d07050385813dc287c19650e1a8711437081ba00e6607280332a17202ee4337c31ac12190cb0868c035a01b4008c0846142a1218d50952067121290658435501b649dbc1b6522a818d60a68150a0800846549cf0115820cc14e008b00a9e49d20465833b86658379a1bdd0dc206e8039201cdc23d019660cb0938d4269a1a810d428681034181aa80db206a909db032fd0a504d420a5819960da018da0e6a11ca215b04a5153d0658435021a890d468681034281a180db206d2036c018d50c6c865143282337c88841b9437ac14a854f41a0c6af410010860085e09dd04004243a119508cc8456022c11d582118419832c21a5d0d348683034401aac0db80cbf4313107786efa468c2ee41001167e046542332115c088c1066197e908d0bd5042708c105744214046089cf2111c0ddc907409c3071043730ddf825705db82ef215e10c0615ea088e119a090e86e0437221b840dca06ed037a811990892126a090c84e742a12468008a4112d090110650c650762427a0791839ea13d03a241a940d5445de2576141e24e449d2090c8680034b048d0205c1a310d1c8681034281a000d444a9a08860c3e137d08bf434621a390d208681034281a200d9006d9035101b50240405dd493a0135924628635426aa17cc17fc17aa0e268715438b21b840dca06e6039481ccc0e4c07322533108e08c30479052f850783070572834b21a610d020685035001b2824e8135a0c3c1376210e1a020c4617aa0836120208008487437001bcc0832849a420d12d3820024cbc2ef44ac50d0206a0026aa317c24e886c9436521a0c0d0a06ab03531024836d9202834621a3d0d020686036c81ad82404150a097604be03ca21e4909e4118d0323050182eea1a010d088687434081a140d1006a0036801b6c0d9804d64901017a90be618da0d9086cc434081a200d1806870230a1100205c1a010d088687434081a140d1006d0036d81b30240443660f6e8f5e43f1a13c8153c870d4387a1c450dc206e5037401ca40e6607310394129982eea1a3124628681030d90fb82eea19610bce06120309818cd0da086d2436a21a040d0a0688034001a880d20103c081706130c6705de4373a4b250dd00610030781cb45efc121909aa92b34350211e40d024b4609c804c109bb049b20eb12c1259b0696092104c7095d811f4283c17750cb08639031d8508837021b9122fa86e1037281cc00e6a11e5215b10871abf12bd03b2213c83b2c13cc09e81eb21abe86b0434081a0c0d4006c9093a04d588fc0680826aa44f4958411f40d580d5f027a8507847f850983b8213cc3df43b7909e61ef20ed484f30f6f040b426504d58349243bc940443a8351410ac205c121523f21a8e0c9a43f20bba84b7025c848e43c8c17790b8205dc42eda47950c1e061017bf064517bf040042ef21965097604bc025f014050a1e8643240d068008e1040b834b21a610d020685035001a1093d41a490d2a8681034301a000d4604d542eea132420e611b50bd5064d17bf05dd43059215834406cc832c21b210d948681034281b400db6102808cc109a8260040b82eea19610c2406130c6905f30bd50a9e4386a1c410dc206e608ec8377c233412190bba855002a88154c1d3e0eff03e981f8d0ae286b8435d21a040d0a0696036081a3809208460423d012a82d8c15a0205c1a4921de48f20be405fe0bd5060e0840842140c66916620c505dd4306018282f5430f808860461426f248a4346c113824841da9088611860d188690434081a200db206d4242706810d2d059e0fc906830d5304d5465fa4464350417790cb2864c03268199517be87354372872b8384848150c9c143e0de4070b02872143d0c9c23fa0c1a17aa22ec1612240418da0cb290ad42ee21b940e4890aa43708190c0e6619960e6a06654393119a83260665837801c2411fc143a0cb0867920cd06d9436da1a040d0a06a0087fa130026b41a1834ac1a0488ac17048fac11282c4440750af086e50e2b070d438821c450dc206e6037401bcc1bbe072820310c3e0c6d10e00bb70c3e03690636832ca195d0cac866c033a0665834081a140db206d2065fa187831b41ba0396c1001090e86e0037981065088c126a090e86f5037d0436824d414dc332c1965094c85da429690d182e6066588cb85dd8243a1b810dc886e1037281bb4805c17750cb086aa0364017a920ca0614089b04e982eea19610c2406130c6505a70ab9113c081704874372245f50dca05d2037a842b50b92126a21ba18da16fc05600af104004211010650dc086e1037484358373072782e590e582e3919182148109880741771211619960bb685d0093505d10bb706e10e67061e197f115802f5218c922a81b22084c102e0c3a32fe16fc055d22e71142090b0685230b07064383a1b840dc606f3039981c38206e449a0d44135a092085310a85061d0cd711270a8506860d6d10850817059e0fc706e0437221b840dca0724039a9030826b900e8230a35f90d061a3622da10370856a1b941c7c072222cf06f3437aa1b840dca0720071f016902d6c440036a43ffc167e0b3e0fe10fff03a9a16883abc1a0489cc16640c360575486e063683418d7e88a10483832c2189820ca908d197f06810da1083e020e8121521d81186080090ad437281b9008328448023321bb51bbe86e1037301ccc0e4e42ae0d2a8686035184d6822b841983720419834086a0826204d6826f2106c242c1a8026b410a00856139e084e13a209c8150a0dc21bb60cb0869e036d032fd0a500526098b049d0921047909210419437aa1b9437244488243c139426ac401854f41af10d1006a409ad06f3037c812690ba40459096104a808a706810d01040b423c0490834086d98205a11e808e012420d241212197e86880db9044a093504dc09af0667197f0626197f06850d9505de4844a18a4877417790bf4441e21da1b4a0bf619ba0800862b02caa19dd086205b715bd06880d2106840351041cc205c1338288c1b202f54414420be1062434621a410d020688036401b640da841da0bd486810d9106060cef06850d2910ea0d2906860d4706850d1d06811abf06200cdd0685035104d586efa43050dcc05ca039385dc82ee21728868c10b0232c15d10da486850d7505d2096105ea430d8636826b218d90d4486850da507244811849a82e886658243a19650dea070f039301cd4215a849a42eda257c0ba60a9e43368665837281c3c54f4121d0cb286ed46efa1b840dcc06f3039981c9c0934866542e985db82ba213550d7886880d4905390ccb0421083306e50e4d05d30ccb0726039a840182ee417790e56073105efa19550c04195e09d68dfe4370870182ac858187ff816e80b8c160a090c8437021c08be832c240a020cc18da0db28681035004d4824321961197e86dc434401a68088412420d9486850db707334370872482e8818a42cac1a040d4013560bba86584340241f482fc17750cb086964828a1a040c240613202305de42fb017e432bc14c8274440a0838c401424341b8c6ffc132026ac1b8020cc17750cb0906b430984195205432fe0bba86584319a18d50c24067a197f05dd432c2184c820c41500816889e08c105dd432c21a010d088687434081a140d1006d0036d81b308234121920621032092105dd432c21a590d30869a434081a140d1006d0036501b7020500cbf433d040a80c6a86240bd5048647ff81f682484174824d411850838135a173e176e0ba405cb093504874259012d024d41219205c196208a0118210fc1186200c176e0c882f7e197c1242090c865842470cbf833d0186831b419e40c4c18d60b8e059d0bb904d709d106e10de705ea4205a1b310d101a1e0c362bfe0e6a100606ef01bd40e4c04664232a121d0bb685dc44af0129024d41b40319c14980a26150a13be139e0c3c0528137f06f50232a116424d4126908aa10662002196608168490434221a1434c419f419fc1996

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 10437 14532 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 10437 14532 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 77, 87, 90, 113, 152, 168, 193, 207, 213, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b38 b43 b45 b56 b76 b84 b96 b103 b106 b124
