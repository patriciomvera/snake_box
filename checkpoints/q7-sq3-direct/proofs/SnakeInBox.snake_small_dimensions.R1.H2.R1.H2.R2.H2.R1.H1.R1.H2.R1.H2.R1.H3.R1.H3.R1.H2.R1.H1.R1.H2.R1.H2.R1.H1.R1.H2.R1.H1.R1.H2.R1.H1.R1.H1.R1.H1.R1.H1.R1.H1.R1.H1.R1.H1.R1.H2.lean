import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209030) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 56628003282983) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 33538661834789)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306960662733))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232238784583) (leaf 52232238784527)) (.fork (leaf 61028197556295) (.fork (leaf 52232104534031) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 134704738771093) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 65426781003847) (leaf 65426781003799))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 136905641205973) (.fork (leaf 139104664461525) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4211047) (.fork (leaf 4243821) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4456839))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4522423)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4424145))) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4506065))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 38656098346)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39595999320)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 5538369))) (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 5784249))))) (.fork (.fork (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 6062811))) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1001175e8fff32a121028097204ba025e01d200e940764076583c780f240f2e03cc21e681e6c0f3a079d935fc1e4ee0ba4535814d814ce5a316d2a0169816bc5e7e1df70400448ba3ffcca4e8409045d824780e8c0eca03b603b781dd60eee477903bdcc17489ea04f581da11d9ccd7f025c01dc5b4628b1a02d902d7b1cdc3ffcca0a8516074f81d441db4079007bd81ef81f140f8b47c703e3c0f940f96328b135fc3e042b28b4a80781425c033d8ca1e1cb4ca1506b8467f81a880a2408cf4f315f88213322da80f02851282790fff317c21698c9e08749079301e651e6e079e3066a13d814d6053602988299cc3628aca05b502d780efce3060f2d048c47ff99385125c075403ae21d781d7c07612d62369f916d40b5e0747b8bf43acc3ffcc9988e8b076f83bbd1de6077c3266a2b2816d40b5e0763a3ba919ec0512026a1933914d60531c60d5d67c0754d7f0ee50fff325721d680fa207d203f4a1fa81fac0fd703f6182fd13d409eb027b029ac0a6c0531053381ec10f4c84b826bf83edd16d40b1a043f81e19c76ce472051307b987ff99265150e0ea707d3a3eac0fac07d803ec982e909ec0a6b029b014c414ce4e20456502da81e0e88cf32385b4e85d7a32a91ffe631c3244a317818be063105db01fb9c17484f6029b014c414ce3f2a193f0fff320b03f681fbc0eb703e303e981ffe04d430f681f71c8f83371c8df0fff050d01450144c0f0e43dd233d8bd8a8a6b02988233cc76ee1e10801048c47ff833d8c83889eb0535814b80a620a67320d81ec51e9c887f2a1a947a5b9b463b6436907ee415ae06ea06fb037e80e0c0e660735039f80fc2e42d07873911c7b5a8a560543228f809308456022ca2258138d30760800848c47ff829dca9f407ba6ae781261129604562a26a11651bd4888f044b03678104e8dae021102678aa90085b5d8f045e083c088dea20d0fff02d883f2da9f40fff03dd231fc193e8caa43622362919fe068106c7836680d985287a6dd0fffbfdd0fff04f581ec510fe51eb7dbf040045d7b8fa11d4c0f7e03ea03ebc100c0bb7305d227a813d604f6029b014c414ce0f5a47a3212e0c7d68aca31ff8cdbcd0ac12001934060c31f71357cc7e8842e043b0dd4d6f2a058c0f9d4d4e03e721628119e497e48eec1ff8ced2130931c234ba1f348b6a2ec20f06820038f450ec004010403982e913d409eb027b014d814ce0e9a474ba12e09afe0eab5748a3aad24760b5e043f98ed9bc4e1d62c76287c803e6182e909a809ea04f5829ac0a6c0531053381eb10f4484b831da01e099aa407c15b2182d78163407c471db3759c144c0f6a6da6cd20ae6d150d4c0b42da80f82860cb6bf632626bf98eb0c174e0380f1509ea04f5813d814d605360297014c414ce635942d902d78c72e04b803c503bfd1dfc8b1a043f8ba0c928a411ec6ef04b8058d021fcc71e8fdf03d921f99bd498e2ac71ae3060fd1638431c518c187afcba0c3a701d3624a284020823d4312144c5b4e4304072d10d728681034c0352cc6d2ae8324a298ddcb9323d2e0bb0e3665ebd82618130e59c65bec0209d17b486d202b101c280e1c0aaf15b70f5647afb8cbd9bdc17617af659c6436901bd80e18070e04db2267c133c0bda4413a1550e6bc1e111f740fbe03d721e91b6be84b8031483268182c1cb4435c21ae50d748d7646bba33fc0d020d060683834281a2c0696035101ad00d88069806a58347c0d9206a106b381a10bba4842e3197229fc144c4d4e07b721f69c6548c7fa1b94d5f26a701f699c4c058e046782c9d0a9d080609000b6a26bf83ee893108fbe302b233d8b6be8a67bacf05d847ff817a4184e0ebb07d501fc01fb6e31145b518beadafc1e21c60484f60535814d80a620a6726bf83eed16bc0fce6e4c872c939685b4d6c85603a66bf83eed16bc0fce467b072d10a25726616d4060c1f7705d84655a3ffcc4be62c342f4817a817ac0c27030b030b80c300cc6066383af80ef40faa03f803f6dc530078844b7935fc1f768b1a043f130b50ae4051404f9929dcba1689eb07b321ea1629098164e9c01b481b7686de46dfac8440dcc070a0387036780da00da7037401be80e420e0e6baf0fff315ea3ad80eec0f2f03e8e14087ff98aad1d2c076603c883c980f32879e3066b8a6013d409eb03bf23c6909700514021f1263e7c6d8a8d08240edf03be18a609afe07726e4359bd87ff98a5c0fdc0fa607d398a601e1ce1ed07ff9685510fc1f72090188ba0970628e420881d500ec2628f66bf969503ab58968747c176109a809f3309701001175ee22f313aa151015140f7e07d703ebc100c0bb707cd382e913d60536053383d691e8ce23d428a188f0783589cd9afe1f06c4c88a1a053f814e40a7805143133182e913d6609c311201e110c19345e18bc62240f15626266bf8fbeb05d227ac9aff84960e920ea703ad03aecc45f3d6608008baf47ff988b9150e0544054501d501dbe0f2607bf01f441f4c8faa07d782018176e607a44f5027ac09ec0536053383d691e8c84b8311783e69c4784d5f9f1d0a7f030602d6c33b484c2469721a041aae497e42b421628085c3f850f9d0acab463048c70e1228680a7c0a7e053f814e40a7861db3066012311ffe621d4208824b80eb88ebec2630fff026a02898c42c87d203f4a3f5b09f417611ffe620e42a302a381efe0fa743eb612bb09c388150f9007c903e6181c19afe09eb28e707c182ec232adc3d88c27030b030b80c300f77467b135fc1f76887f058d04079966606d20368987c01ecc89eb28a0dfdb84f3222ac2ab0209e15953e469afe5a3107dd03ef8c0e08a6b02988100116b408cf20b3a3058396886b859bda33fc0d4545020bb08fff04bd025ec097c0e9603b301e441e5e0799479b81e701e7c60cd427b135fc0f28b63a058d040a50da406f604db2182016b506660bb08fff308fa27a813d661b044bd025ec1d2c076603c883cbc0f32879c079f140b916344d7f0f2905d84655a3ffcc28885ea061381858185c061806630331c1d7c077a05e502f381fb68f6643d42c521097006d2036881bd80e604965485e01820c2fe0fbb458d074e0302c8dbb436f236780da006e806fb81be8c3088a77053d813c5135e272ec2dc1d3e44f3228f8203243e209188c4f05650fc5d184c85aa033f03f39c2dc615470af836783a7005d64e9f21ba0172ccbde0918853802950f764c2968d9e06dd837cca8a009cb424c226bc0dd29db9436806fc8246385511b3c06e806fb8279909e288af022b026bc65ef35fa1b760df3070502a19c29a04e66a3404d984c30271d8a4c12310dd00df7024c276e5089809af9afd0fff309da3ad80eec07d203f4a1fb0a4144d7f1f6f0fff309a03e9c9afe0fff2d0aa21fc3ee58308c260841103b15a8082ec384a10a8c0a8e07bf81f64a4ee8aca9c414d7f2d1881f0419340fbe03d721e9109704d5f9ef960cd308b98465184e075e0779e071b01d2182308b43f5b05fd84510825832a0bb08cab47ff983690bd40c2e030c0331c1d7c0fdb467b135fc0a241cb447ddb45040d7286ba47bba1a041a0c0d3e069d183d8163460c9043f827ccc1d891de203d054102a102c6810fe60ec4367236781bd404dc426360e5a80fa36f90da406f60387013718c6e402e0d9c8d9f46cf01b401b7606fc022e2d39808a40f6644ddc1fc87ff983500eb80cf626bf8144af48433d89afe0512060d178e90eac8411b4630f37a1670412049581deb060c1500a39e86d2036881bd80e1c32f98b03041226bf968c43b943ffc1d6c077603f4a1fb0c1648eeb079701f440fa407ea07eb935ff01cc1001c150840a03b201e481e744d7f0793b6950c0703bee175e8caa7041a178818be0630031883afc1dec07d805db1826c9afe1f7a19ec51ff42d302da816bc078947e7a1448193e86c446c52363919fe06810685033f80d1c0d2e06a3035a81a36358e48c58b54ce56c1001c0f48406040783a9c9afe0eab467b17c1efe3c2ebdc0e085e003bc03eacc0e20f0f66bf969507dd535ff01c581b115944f570306603b82002245dc0ac8409022f022f81dbc0402020201dc5c074e05d076322da894b166f609a86059467f81ae0e5a41a181a2c5c88bc3960534543833daf8e580fdc08c0f9a29ad38129090004d4067b0144af0d5262139688cf602885c99b022180e2f8ad68c50b4c336f42890306aec2580e91f348cf6300c5f1582886037b01b6033867b600a867b5f07867b5f898246224b80e956fd219ec0fff3012a22ec1dbc0eeb077723bc89afe0771458d16950bfb685121d8d048c47ff9805d0824092b074583b2c1dde877a26bf81dc9b4a80ec742895f898655a3ffcc01c8cc607edb35fc1f768b1a02885fdbb004a3cb80fa44d7f2f83df0987ff97facbfb68a1a2fff21e480f30cd7f0793b69500a243beebfe6dff747538d9b01d56da5402890e8eaffa935fee4242b28be0f7c561ffe0fde07d393e4515945f070787221fee7c43ffc161e48c62fef97f8c9f228b172d1a07e1858d016309afe5a780fb50fff03cc335fc16343c9e1ffe5fd02fe321d900f240798479b135fc1e4eda542f838efb820023ffc080c0ea7075ba3aec9afe5f0727acb695074757f111dbd7e260800891747ff97e450b4c3ffe2fc3b7e2508bc08be023001db01ddc8ef2077b8100808085e3c025c02da80ee88ec6559101949705086c446c521b19085c0cff03408341c0d6c06b806c7836681ad40d0f021a22ebdbf2a076844f78726d5b120bc7431f1f7486552312892ec1f3f18af0fff2fc4a1db01ddc8ef2077b935fcb4c97e1e19357e161595722219344f5707ff97da9150e0edf07bf01f441f4c8faa07d7812e0beee8aca05ab8162567b43e69b4a80b1a2f1e03c191f3e8b56026a027cc10fe41376ee62289a4c04176119568fff26bf97c70be7e85e9061701860198c0cc703bd03f6d1f76df58043f81e210a29747610fe04b8058d027ccbe9e0fce45af130b50b11686216ac4bd924d283ddd725a0fc66fa3903787b353089149e04ce0369013c50da20df748fab7d987ff97ce80ee407dc47dbdf1687ff97cd41dde07e92f83df14824637c79be2a84620463024ac1df409f3043f966f50b4c0b5e077532f64934e49a5076b37c8881bc1da6099c313d46ff325286ffd7c1cbe137c521ffe077007d3a1f581f36df07b9255f0799bf087fb9b10fff043f966f5b9fe5cd802d301f181e1c851402d89739c7e5c1fb0b9e63ede08008fff024001448bd8a875a079701f480fd287ea03f603edda6ca85a605af03f29a6a45ee608be0194922f04bd908c413e490d888cff069f9269433c25e7d44679049d108f07360c1006090e5a345940d7286ba68e8a1ee50d020d060217028980d300d3e069d1774c09700b1a04f9926090da40dbe022e2114813765ecb20fe07b08267013711bd48d9e0367060583d342ebd19548fff2f48217840c280c2a075d01f201f560fdf02ed02ee81fb48fba6f5123068a63485a605af01f99bd50918b434737a9d19fe0a2603620b5047bb57a90097009f3043fdd3285130b5287bb44e1585c40d7f4360a33fc1a0c0cfe034701a3069dc531a42d302d786ed6ab0642170289813e7751208008baf47ff97999097404bc03a401e480f308f276f40a462d0d1c8cff03512e2ead18a169816bc0f2b448ba32a95c5c88cf0351235190d488cff0340834280d1c0d8f068b836281ad60484464fa11c418f40b3b0248232d916f42c9a1ffe5e3d07ef03adc0f8c0fa703ee21350bc808c160e5a21ae10d748d7646bba33fc1a0c0d070685034580d440d4e03620347c0d9206a103420462cbc82842e2cdea169813e65e424513176443dd5759aee2c2d6a6a35721d0b4c087fb42b04d4bc750b5e249e59bd8200378690ea00ea703b001004100e0eab425c02c6813e6087f209ba169816bc07586f13972643968726e144c5e1b43a72233c0d8c8d8e44738341c1a140d0f068d810d16c9c28996a1c17611956de0f45eb819881f7c84b8058d021fc917c85a6bae704b82ee59781d1f36d27e45af01698bad01f42a6b485a62e43b75d10c10060928a081ae10d7286ba46bb235dd19fe068106830341c1a140d160351035380d880698069f0347c1a7406c9035081a1023165de804f9dde5851303db916bd7616bb980f6e6ee9210b8bba65dd503d72133809b88dea46cf037ec1bfc09f61c09231dc64fc32a99f1f3dfa92f410020800b79c4485a232c119c13d75a9d087fbb8b0f7f03e0b684116bc05a62eb407c4865523ffcbb085c876eba218200c120c16035c21ae50d748d7646bba33fc0d020d060683834281a2c06a206a7035fc0d880d97034c034f80d640d9b068f834e80d9206a103420462cbb124d466ec881ee9930486d22eca81ec59f1e09bb065b248c42baa8a4b7e390fff261101f850b114eb6080089176888a2968148e1ca742482105a702c2d78163451412e91972643dc41001175e8544054582018101608cf0593a1ad11ad48cff034081a381a1c0d1708c5afe28e5a5c8787ff81d801dee0f9607d783f790f148b5e03f4233d80a245c876e4c9cb487ff8257cbac484b81fbd0fff2eafa12e03f4c3ffcb37a85a62ead212e03e343ffcbaae84b81ddd0fff2eaa212e07c5c3ffc09700eb707d303c3919ec5d4603dd21438b90ed11145230fb7da3d61ec67dbe973093050caa47ff8309c0cb40eba03bc01f200fd40fdf07ed23c3db37a85a605af01f9919ec0512025c0ac010c1008cf058d1748c1eec8c7f04738327d0d888d8e467f834280d1c0d1b3a67048c64c1331400da40dbe0375510487ff81200ba1e5d16461381fa8b9263f6a1ffe5d0b475301db81ef60fa647d55cd887ff83f5c0fe05c930fdd0cab47ff973fcb9f08cc6075d83bc81f1e0fdb45b51723919ed721619568fff033001d801dee0f962e6c0fde87ff973ccb37a8b6a03e35cf083ad03bac1f15722e1ffe59bd42d302da80b620eee07c583f2d19ec0fff07a7213e0b9b4536d07ff87ee40fc285102e4c872d093063613b4690dbb68ee1d6fae6922da8b9245c962cdea1f46e47c32a90f14078603c103c1c1e0c0e8f0763966f519ec05a605af126211dfc84f8025c02c68b7d086080e5a21ae10d7286ba46bb233fc0d020d06068381a580d4406c4069f034e80d9206a104dd972683ade08ba4a5d81171089804520eb08e39d1dfe8d9e06f501371137484c604bf8575409d28cb6452d9c9f850d48fb835c21ae9a83035da0918892e0747a2daacdec3aa80ee007d9b91b07ecb9174931985b527e45b50f0787ff81dd8b4921fa60b4d68c60a2571f608803b1e0b1169161ffe07dc47cd83eec1f6e077207df5b3d867b135fc22f0117c2e0cb71d81f7d6d7e0bb08cab6e2e22f5c18cc06340331021fc09700b1a04f9966f516bc07e865ec926941ef48a26206f01ed170288dff438021b400da40d9fb38d5c5047bf949f916bc07d065ec9260c10fe04b804f992694a0621edaa6b48b5e0246232a9195689f3043f812e016345bf3428d028d8146e0494065f81f1197b22b22032921b1119fe0d37035c0363c1b3449a507b522898930486d206df037e81cd4045c4229170780f58dc2308460315d92ec0cb6461b81e893f723e1ab84289bb23310caa465b218696b44133809e288ab218104f649f0c3ffc1fbc07c607d393e4513e6087f2e00847802310118b24d1b7015122e8fff051301ee9119e5b4d67c50484ae01347a50da56fde1fff6fe21ffe0a7e1f6fa1ba90da40e560d54904787dfa1ec681bc1ec61ffe4c221bfe07e1875f5ac4867b0144822f0117c08c40462c9346842e04f98726d6ba0194a09a809f3043f96e00b7b88a7f0804239f973b406d2201fb24c8ee156f001dfe85101591019490d888cff035c0363c1b340baf465523128807ec976062ba3bf9196c861a0fdca2f1d1b7c85fa031f02aec0da455684263121982002176119548cab574192514823c50ce450d014e4144c413b48be046200ca491390c4a01b111b148d8b467f81a041a0c06b606cd01a481a5c0d4606a796e25807e8a5e1bec2fd190aa45287040b81050112e06d2065b220591174870c03870332c6b688dbb456da33290b8c0d9e02b22312c181661e208008caa601fadf61082808165ada22e386b8632da080089eb0297014c414ce0eff477f245f00ca4c2d524a28f5ec0d888d8a608f1683119fe0681286721b481a940d460513104ed0dec11391e4e826d9098c099e0507a209d11d6b7ce7ab20f9b07dd81f041f6e0794075596cf509ec0a6b029b014c414ce04b8213336d3827c934726cae88cf032921b111b148d8e467f81a041a140d3f06a30346c13fc850042422678508e5049ea6b4db39458781632d63c1698b66a8f8e1eac87c0ad6da27a813d604f60535814d80a5c0531053396c98b64e3ffe03e083eead92cfff87cdcfff83b8d6be10cfc0b5f025c0fff86fee0eab03d721e9127c88fb64515135117e5886d20217042f110ec0dbe03750376c0e220714072701b391b3c0708180081f69195488cf20d5812191a2c8d17467f81a041a7e0d9a06a301b3013fcc13a0cf0b4a1c65b4fff80f280eab268e212e07ffc07ae43d22d95d119e3b1e0217019497af606c446c523639b4188cff0340834280da4068e0697035181a3606f602802d7427294fff80ee20f9b03e081e501f740eab2d63212000970051204f98e4f120108e7e436901b44217842451ced169743ed44f9019ed347209188fff0208010440882088a0445811180e8c075103ae21d780ec207622d3d21698b50c5ab145653d5983ab22d7816d407594747a33d80a24065248c4045f097b206c446c7233fc1a140d4a068d93e49085c04b8022d227cc1b768dbe46cf01b481bee5a9124d283a79799e1aa91d3709eb029703a6d0e98ab365e67814e41d3c84f0463f81318e61c2c3cb5060b1a0ead0aca02c60caa8757d69f516344d7f0ead4d7f03ab221fecd0535fcb4621d5ab4de8eaa03b801f580fb20f9b693f22da8b4303c1eb4ba88bb03a301db01dd60ef2077b81dc5b4c88b6a2d0c0ec6acdeb2961163404b8249e1099916ac1dd209188cf61aaf969491256077a03b9368601d8e8b6a043f59bd864d169381f6e5a189a395a182d1d9691d1fac07ec03c322daa9b2d69150b4c7c9ab4205a3e43c4225bc10fc0b1a2ce25a09a98f366f510fc1e2a0918892e075f01d881d1e8b6a043f59b487ff81e641f4f68c210ff66f619ec4f915aaf968ad0a24d1be1ffe0f0e6d13821fad0bc3ffc0b4c05b107e5a194914b6053006552dff1a6f043940360232d90d0206cc86fd051290cd4f91456503ffc1fb60fde03f4966d03ee43ffc0f8c87c903e657188246236f80dd4761a0f10ca77026a027ccb3dc355f2153967cd84e88d7f4360233fc0d020d2f069b81a781b1e06cc0625026ec0a20445185070f666ce321b48b37c53421eef06080e5a21ae10d7286ba46bba33fc0d020d060685035fc1a7c0d9b069d01b240d0859d607b336719924006d2048b212290e1d239608008caa4625026ec18b48c37065b2292c92ec138707e72205998040414056f328f0413c36f80dd45906143459c1028a0788851303ddda283417a099c409e19568fff2cda219880ec40efa07ef22c68097122fa1ffe57072cd4a14581d3e0751076d03c781ef60f8b690150c085d7a3ffcb34085e205e303afc0ec2077c28ff87ee85d7a3ffcb32e85e002f083ae80ebc0ef329360fda867b03ffc13e6587544f5813d80a5c05310533966080eb80eef03e303d390f62d7194369036f80dd43edf1ebda3d88246362b4b2c0888a044581118092c0e9b43a6222d985aa04b806dda1b791b7c8dbf46cf01b400da40da706fb81ca41cce06fa03870acd91c9e411e056f22b7d0a72053c2c61b5c782eb562f40970048c609ba22ec08c20ecb076f82068103c0492049381da51d9e8ee76b8190b541d8ed92e159b21b481b7c0df206fb01c180e44072407270434908b885d645bb016401956aaed05c5a2d68150c8cd612518abcd13968b3704bf8233cb1fc0500459321a89b226163a19568539029e163e008b8859005ad0233cb22486d2039101c901c9c10d242eb22dd817168cb705cda2cdcb1fc0b2a4593215381536058e6100a33fc6b3417610e14070e072b1047815be85480557a179017e405f62ab42276c139686fa436801c98175c8b76059521ad11ad48cff034081ae01b1472ca1b7686de46df236fd1b3c06d003690369c1bee0e1603948399c1cf606fa038481c840dec070e07279047815be8ade45d7217590a900b7602e31635cb1b40590155f05d845f9017d84e7c1761ae3c58c34270826d9133e0bda42b222f6c154c2b08466582d68119e0b2a435a233fc0d7024504e5a1b1682ec213c5135c099f04e5a17d85ed4123119568edb04930125019760cbf03d621e89ae3284b80369146c51b7c411e59dc181682b9162a10ea40edb078fcba4825c01231b10c4e08423083b2c1dbe07694767b5c0c85aa1fb94763a36ed1b7c8dbf46cf01b481b4e072903870393c823c0bae456fb5f3c94b28b7602a40b514396888cf05952978c35c412311114088b022303a6d0e989fb946dda1b791b7c8d9e036801b481bee0729037d01bd9e00c12311ffe583644450222c088c049603ae21030081c5841453f029fc0a78584b445b217611b7686de46df236fd1b3c06d003690369c1c2c0729037901be80dec070e072790478175c8adf456f35f3c0aa2057a02b222738181d2b16116c86de46dfa1b401b4e06fa03990393c175ca4a90e99583d6bd921b481b7c22da116c8dbb46df236780da407292b9c579d87ff95c54afbe0eee077781e600f8c0fa62b8ca1b481b7c06ea2bfb1609d0a212fc21ffe07e16c1103c3991ff3ed21ffe05121f6f96004b00886080e5a21ae10d748d76467f834181a0e06960351035380d6806c406cb8347c0d9206a106b382d6891f6058e28b981ee9a4a485485c4d0fff2605113647e5c462d0d1c8d1f4348233fc1a0c0d0a06bf81ae81b2c1cb4ae3f0fff050d029f8144c05142b8521ee91e1cd7e24e5a21ae10d748cff0683035381b2e0d1f03648462c16b545ce1ffe4c1026050fcb824635c85117604610231024a81d960edf040d02078092409272bd783b9daf6e8a1aaf9505d864c9a1b480e1c0e5696b34a594e5a21ae10d748a26028a033fc1a0c0ed64763a34580d880d1f046782d6823160484464fa281e888c12e0af6486d206df07ee4767c1bd80e1c0e5697bf0572025c15e8120108e7b439f236780da006d906dd81b701174845c4228b0b5445741440af380588ae77411eae830400448ba182018340609060b072d10d7086b9435d235d919fe068106830341c1a2c06960351035380d880d97034c034f81a960d9b068f834e80d9206a12bb7a1450144c0ec7476b2462c918451114537a326c1474513f0248345a108e004fc5cad0caa4655b5d59ae7086d206db036e81b7c0e4e073f043491174845c42eb22dfc08a288ae466535c0c19b605ca0763a32d91dd48b5639850caa6ba0a1b481b740dbe038301c881c9c10d2422e2175955da0b8b445721718150c8ccb052781488196cc2b11dad05d8438501c3830328adf45f90aaf9aaf95cbc68de3b1e0bb086f6038703958823c0ade456fa1371154d047e0912939246e52372d0dcc8d9e036801b481b6e06da06df0114508b8d703115d57182901413782c44efc82ec232ad189e0ceb030206268368d70c83b603c7c1efd4d961ffe0e8b03a803add9c1052021b0a123190c1142ee0e1c0e56a6c70fff29b281f1a60943ffc161e5702458d0eef828a535d87ff83268a81e89ea04f5813d814d605360297014c414ce53712a0802c681fb40eb703ae03bb80f3007c607d301ec51e9c8b1703f0b51210900048c45d7a176119548fff2a93a29f814fe0539029e028980f74d65a43672367d0da286d446cf01b400da40daa06dd81bb01bd40df306e38377c0df80e3b039701cd00e8806ea073f0395c823c56a2022ca11300930894b2b54072d0ab44899f2b5a22f690cac0c372abd02f6dd7241761133e0bda45ed95ab916b4625219548c4f065b2336c0c4c0b5a7b7506b8435d233fc1a0c0691068fb13c82462114808ac08ab04578126111f404992ae0217611954897f04c382f690bf4567b2b43272d10c5206b9435d21a041a0c0d9b068f81b2420dad36f196d0baf47ff959a10d929894468302d580d740fcb45e3b0b4aab1432ad1ffe0ccb061b83329acdc8cff03470b91d20da85c605c78b4207e5c1a881b2e050043342231c16ec252a175e8caa465b2311c18f6556205e3a1ae50d74868106830366c1a3e21f320db048c6af2a36ed0dbc8dbe46cf01b400da40dae0374037dc0e520e7b06d581be80dec411e2b20a1158115604984413b381d130c09db136d0baf42ec232a91956d6172b11826d9aad089e744c3017e80c400c4b03020209d1994885b42110332c11bc556205e3a1ae50d748681068301a601a9606c9026655e782ec226b8133e099e05ed2209d0aa80414044b01085118e0b5aab89040042ec272d10d7086b9435d235dd19fe06810683034281a2c06a2034c0352c0d9206842afba26b8133e099e05ed2209d0aa80414044b01085102c88c7023901211a3a6241a0bb08caa4655a26d9aad089e744c30312c0c08082746652216d08440ccb046f051a4196c8c7b141f55cf2adfa1ba10dd286ea46cf01b400da40dea06f981bf01cac411e2ae981165112c082744cf55a28455822bc104e8986ab81044c022ca22ac104e841405ad0233cab888c160e5a244f6100cd95d22f0145242390484880389b6824623ffc0930894b022b01165111e08960413a1088133c55482ad0a625116ac0fcb42b0823dc10b68dae46d7a1b611b3c06d00369037a80e540dfa208f1358c27842ebd19548cab6ab0155d50cac0ccb061b955e818ac862003110279d178e8df7437e237e917b60d9e036801b480dc00708070d01c801cd6072a039f03978aad0846c05c5018e0823c0cca42b10303d4f188c8f9193091746bfab3f919fe0b7b289b0baf46552313c196c8cdb062395588178e85fa2ab421b481bf40e6a880f05d8437b03958823c0bda44c389b6861b0cd1462b432a91ffe06b8435ca1ae919fe0681068301a441b360d1f0836a2328127e8b7b065b2311c18f65287033923f2d0b8c0561047bd52a865523ffc39688629035c21ae50d748cff0340834180d22069806a58366c1a3e06c90a34841b51194093f45bd832d918f6528703392283d1f9685c6046f015849a02885b49be06f08246232a919568fff159b350d40da40dbe037501bc01bec0dfa0383039981cd40e7e1f6f953e80f74d4cd4e5a218a40d7086b9435d233fc0d020d0606cb8366c0d92413a065b2336c18f6528706652bcb10ce48fcb4334829dc0b8c4d012a2804988246232ad149e04ce2a70a32dca9ce8456024c228f8a8a0ae2f58b9a33981bd48d9e06fd837f813ece0521956845944f3b06a519ce09c69317048c42ec232ad189e0cca5796228fc0cd2545018e701261104e84562a26a23d813ce8dea4313236780c089596122e848c465523ffca90054af435c21ae50d748cff0340834181b2e0d9b068f904e8196c8cdb0623831ec43e6528703392bcb109208fcb42e3029dc09324d010931048c45d7b52840930d4506a33a186417b60bc74311031f818ac86c148a90c9e82ec232ad189e052a022b1513508b28dea46f5a37bd112c0d9e0368036a8104e8729038481cb01c3e099e208f0279d09e089c605432339c199486264665817900c08278c59a2c2c0824622ebd1ffe0d8f4364a625119fe0d0605ab035fc0d740fcb6a30831590c40062205e3a2f6ca8ce049842950115813ce845944cf2e7e8655a313c147c54505717a19a430f41231175e8c4f030c830d8178e85fa2a28012610a5404562680a11650b980896031311334413c28f8089831ce6293052a022b01165112c31747b5f0fff0787214506b0c896e036901ba8a840542207e5b50d4a86c07ba463f950cd1b1e8cff03620c9ea7e2d2b8836a32fda486432a918fe5426065b34a1d1b348d9b467f81a040d2c06a2036201a8247dc32791b1486810366413a93759047a9db43ffc0c101cb469db01ae10d748d7647e5a33fc1a0c0d07034b01a880d8806c90350c8fb87ffd40d87ff9503116343e2e1ffe5371058d03f681d6e075c077701e600f8c0fa6058b833d80fc2d3780288032a91ffe537b430403068396886b8435ca1ae91aec8d7744f9833fc0d020d060683834281a160686068b01a580d440d4e06af035fc0d880d97069f01ac81b360d1f069d01a840d0853ad0787225b80a28413a065b34f49918453b10f750400448ba3ffc188e0f4e44dd94ec40f748c7b2943819c943e60fcb4836a28e814de8937049b01268a76c07b149c38275d102c886a05830b9dc0a9c20da6b0cc936248601b480dd4e6f21ffe4fc50245211ea47e41001122e8caa47ff8462ca6ce07b169ca829bd14740a3b0248232d9188e05c910f0231ec193619e126a330178102cc127041589ff865523ffc918407ba451312609099c04dc4369037a91cfc0d9e06fd837f813ec3812463b94e08364032da19568fff066583329193e864905ab0fcba43303ffca0363c3a1b1e86c9467f834181afe06ba0e5a37fc87ff82c683f7431ed0f9d0df865b523fd0dd48dd643690369c1cad263619548c4a9d53535a69050fb7a08f142f115be853e20dea15516d0c24591b94d1dc926d048c4655b4c790a340a37024a032fca6a21f06183528fe09a80cf6299781eb113dc528d03c13295c12de0514299834d041634519907b52287a228c17610c100b1a24900d139122cc8e2056fb23950d9c86d446cf036a81bd40e5704dd29ece811d30b07c3413a0a4ec078244b781e0994ae0514058d027cc65fc86d206dd036f81174845c67d711e00245433d8a56c8b0f058d5319a94651fc826a01440097052da453b829ec14fe0541033f033ec20108e7b439f239f90e808d9e036801b481b540dca06f5037cc0e6206fc0368839581bae52f403c2334712fae091642452182484d242f610b1958ca96e816300fb4cd6d0ee0107546ff8cd711c10835fd0d8086c2467f81a041a0e0d2f069b81a781b1e0d5f036601aa09e7308ce0c10514126248f6ea96b81e110a294a96a54a8a2607b73450484cc8b5602c601f6983aa4d731bfe335c46612382106bfa1b010d848cff03408341c1a4c06aa06ad8363c1b340d7a036601aa091844d6526b30a6f848b3408824554a2da51c0512295201f69097009f319a5933ac217842e51ced10999201051412810a28987b7450367c7412e013e652944304145041edc8a262810a40211cf68e7e46cf01b481bd406d1072b4c49a13330b9530ea10bc27108d57da37c1350a3fa84e8a4ed5286453f025bca4021e120c832406a1800784428a14085087c09f3253b84e99abac17611ffe0546054703dfc0fa40fa7425c4146a8ff94828a4d851d25b2182c68a2cc8572291e033da935c1f228e9548b09268848c4655a14640a340a36051b8249809280cbb1b21812e0163409f3197f21b481b6c0dba06df011711174845202c40ce92927c2b7da03e90141c350c4a04572205c0852042a0228b49140a120f6a4523521d86ff237fd0e028d9e03680369c9a36872a208f492f8246232ad0a7c0a7e053f82898a18087c8024a032fc1ed4b643058d033d8148c522a48c5a16219d24162067480c4a290d9487508a4045c46dda36f91b3c06d203949047a85e541519f0672d20d9c8d9f436a236780da00daa06dd838681c9606dc07238395c08b885d6608f022b98bbe2b7a09188cab45b7816e009700b1a28a7b47742ea429f80a8041cba39f0f9707ebd1d28289147d91efe07d220d6021fc0971383aa3de8f9707eb83d9d13dc087f28f6d0c0a8e7021fe8f3429f820d486ea436901b441cac411e7df9048c4655b476916de05b822031476c8634d14f4725a7db208f42c69a2d5430114fc0540083521ba90da40b1a65fd0c9b99dd04b8a181379c4465942482a1356a8246232ad125e051a051b81f20124c0494065d832fc0f5889ee1b21812e016340cf628cc83da9a334ca0e03d1346c5823c8729472ba36781b540dbb036a1816a8d1a1b391b3ec90c46cf01b4014fe072007258391c0bac8bae45cdb46845c5c605921b742f20bb086ce436a236781b540e1a072bb327a8c5d166862782898930484ce0369036f81bf40e6a0278a1899860427b3680fa40506f552fd13968d1874dce86ba8e5a218240d7086b9435d235d919fe068106830341c0d440d4e06cb81a601a960d9b068f81b240d42517224615111848ba32a9193641ec452d145a109f809f726f80404188b414195bf0282e97163e1a09188cab45b7816e00fa40fd603f603edd18341cb4435c21ae91aee8cff0683034281a2c0d1f036481a102316514c043f82c6813e7451e0b4c0b5e07e52239ca1f33df694e28e4b4727236780da406cea1790b5aa26b31ad8403091746552404014740cb649188124113760672425509d782002245d396886b8435d235d91aee8cff06830341c1a140d1606a701ad00d880d1f06b381a102316511542390239c08e0081642c70124108c8379c441714458a20a29be140e327e122e84846888a291cc26c32a9396886b8435d233fc1a0c0d4e036201b2420201cb3196d2cd00909093e0b2507220392039381cfc045c445d24020a192849104a30763a4c5c245d195488cf286d012111a2c8d174346233fc0d020d060347034bc1a940d460354835a80d980d4f20f99437114b405240523923b4196c8490609d02de8e025079028d2730e195488cf0242330951a2c868c451d833fc1a0c0cb646a7831ee866474e03a6d4312148c4c254808492b8246212610a50095b26240a869f7ea1b481b7c06ea9a950b1a04f9821fc96ad42eea16c17620bb0887f0814a1b480da206f603870395a097c17611ffe082604bd025ec1d2c076603c883cbc0f32879c079f0206c103e05e602f4141a90c1005100246335fc39688794435c21ae919fe0d06068b0347ca0e285a605b5016c816bc077e43cb2d639085c0b1a025c027cc136c8dea46f5a1bd91bde8d9e036801b481b5406e8070b039ec0e120dbe07270387c2010045c445d2159015b68aaf457b0226821922eae1634502e429f029f86c741fba485e89b6a8228144019ec4d7f03ca34121a0928b1a2817228980f1c85881c10935c46ff886c0436121a041a0e06cc03540d8719a2d09d11afe86c04361233fc0d020d07069b81b300d50361c63ed41d7a04d077e428a02c6a81741698a0600cf626bf845f022f0079445b502d780efc879665ec84620097049832787210b813e649a503c722898e4dcf1e99aff2626a0528541067d819f09aff087ea04a04b819b6cf7ca5308f2a825c027ce7c4c2fc85ed481a824641dc813e73e3a1174845c4d01ad85e22a43ffc09004fbd458782c5c0fc2c2a7043f025b86ff88d7f4360233fc0d0206cc27ec228ac09188fff04f9818489fc807ba67f693fc40930cffc46e52938d1b3c0e7b669f091642453238808ec08ef27fa2cd3d98393fce91d698fa1cf68d9e3b3d0dd756e2a36a80e80cd3e09188fff02488126455b8b34f543783f2d8274a8ae9a84cfc503690245909148dbe0375039f83fd808ee19a78816131f41231881609f327e793f459264cfc55b6d0fff222887ba848ba3ffc0932049067e381ee9148e4f8b88554fc52491048a86e5237391b3c0da7036701ca41bdc411e84f34fa127d313ee40881304a0a28044002c4110c813e608ba422e33eb8122c848a623f962d86e5237391b3c0da7036701ca41c3c411e88a948ff437521b480da22d7c97e50a2b27cc2150814ec0a7a02a0130850da406d166f9044004f98cbf97df486d2073f334f88c5cf0e87ff935fc3ee428ecd364326a7be41df9087d3812114f241a08e0613e2190cf8403ca306a90c11253a0c2506aa9c3a06b944dd81a041a7c275e1376580a6ce0de729e0e842e278493dd11ef607be26bf93c303e04100119ec4f6d420501e489afe4f0c1e4f0baf67b3a17880fb04d7f278607de85d7b3d850bc00fab26bf93c307dd421fc9c404f5427ae33d683e7535fc0fb4858c6ee504004407cdd78200210249afe1dc609a84f4c475303e69087c060c078322d6dbcad35fc1d560771021f042f10f0886ce4368a14481b3c06d206f9838281be40e7e20e4a162008b04f389ca70c4a9d070c160e5a21ae10d7286ba46bb235dd19fe068106830341c1a140d16034b01a881a9c0d7f06cb8366c1a3e06c9035081a1023164f0e07db33c4c9e2807ae44df8312818b487a4430c9397c367e273a9cc41e9213d6052e029881eb99c9a1e9216ac3670090d0b1a16b02477a0e4c3c989afed8ea9e048f2626bf81e511635082a0800cefb420501e489afe49341e4f32fc19554e1e271013bbd1f348cf6030613bc198a28f4642c50fe0c3e752364783433d89afe0fba075581dc40fbc07c0272e13a080f5c8510026a032a918944eba03c23236592f286080e5a2fe0c3ade4974435c21ae50d7487da4587833fc0d020d0606bf834f81b360d3a03648316913760c37065b2292c92ec15d544eba3ed9098c0452026e211651bd4844c06cf0b4955b8432a99d3686080304872d10d7086ba467f834181a9c0d7f068f81b2423164ea303ed2162018b48c37065b2292c14de8a3a5ca5058c1ff32e6e966964ceb03690225c85ca568e84ccce2120ea87700215a42e5462dab8d01afe86c04361233fc0d020d070697834dc0d3c06b806c78357c0d9806a827419230c3ed50a5a154c13a080c4ce224289013500b1007a4643321820182c1cb45f7ea1ae10d7286ba46bb21b4819fe068106830341c0e0c0e7e034b01a881a9c0d9706cd8347c0d9206a108c59397c14dec94f9c5d0a5a246106785677427ac0a5c0531053381eb980c487a467113392816b5099a0800897f020b10c3517b6130a1c9c0e7e21584e2e8655218203968befd435c21ae50d748d764369033fc0d020d060683839381cfc0696035101b101b2e0d9b036481a849c5c8cdb2158032d91f6cc2e539850caa4655a615519948a4f066583db983c632da19549cc2065b22e3a674537b03c250c0213342a1c9afe3e6e1595383619548d37434e234e91a768cff0340834181a0e0d7f069f01ae80d940c5a66159f24a70585d882ec324d10a8c0a8e172993c582b94ba684c301139cddc232a100c2ebd9bd885e0079b83eac1fbe0c9a16fcb35fc0c100fba66172cd847dfa86d2037501c180e440e4e2486493a851d029bd13f6c8c233c3040066f22102809720792079d8cc309afe3c9e9b144ddb454383c987f0a330c03e723e690b14cc769bac874907538cc309afe3aae0bb0cdd044bd935fc0f288b1a21914dcb26e60cc309aff018a9aff245e0ae44da720fea18207dfa86d206df01ba80de00df206fb037e80e0c0e660735039f80b2042f44288125e53968b12c66aea28f8089806b852508148855c8a245467f9368d118e097f0351014c8280417610a8c0a8e26bfc146a0feacc300c103efd64ba21b481b7c06ea0378037c81bf407060392039a89afe077103d23357514ac052a060b0f6b55b588b9b4fc4c96382ec232ad17ae05ec0633018d00ec00ef707d7819700cbd24ba15953502448ac94d436901be90dec06d0026ca1b781c16045944ef8a86868b2ba2a4ccc1a41854e8d0a06cb13dd835c21ae919fe0d0606bf81b2427badff29ac432aa445a8a3b83d904e1136d0a5a051d8b81865b440216f0f33fa09188a86451f0126108ac4d45422ca2258138e443549ec09ba9fff24ff51aeeae3166f7058c1c790dddc3a70ed3e091888ba4b68a251a62e4287d8a2cc4821de41b44217923720da210bc79a9040045d7a3ffc19ec060c2454a12e40974097604bb812f00e90074a03b203b2c1e3c0f1f03c903cb80f30879a079b03ce81e760bbe025c134881df6851205adb2e993bb014424bfc45e0090c890b44671436a6704cdf86f5037cc0e6231731397048c42ec3236d1114088b022303a3d1d36874c428a010f808b28dbb436f236f91b3c06d00369037dc0e5206fa037b320b822b0257992ce116614ee0a7b067d840211cf6873e473f30b8c1b3c06d00369037a81be60731037e01b45e96c100183c831ae102d09f3085e0e772175c32a90d7286ba4340834181b3606c908c88cb685abbd5983b883aac0f088fbb03b901e501f360fbe03e081d580f80096f2644227a813d604f60535814b80a620a6703d721e91087c051424a6216989310bb1e03292ac88231006c446c5233fc0d020d26069f81ad81b1e0d9a0349034b81a8c0d6a0366132bc2ca0100899490caa4587816300fb4ac8c609d011a0196c9b1616a7231e90f9c176119548cab4b280f5ec98a63c9d0c0b21f691b7686de46df275bd82740d9e036801b48196c86e803a101bd819b6430d46652ab9c17ce0a3f0d8e0cda84f98123198cc4c6b453f840211cf6873e473f21d011b3c06d00369036a81b760dca036e01b441bae2e79210821698174c045c4b280c730115c894b024895c5828a014403c0a85a6021f330a8587931610b4c4c5f028a0b7e55d1107262010c2f657440e7e82462760930261d8e0931043e2123040200f48c2445c790e6e1da7c2d6d981438290e0c8d9e036901b380e5206f6085e4279858d124d110fe045c4455022e9175685b205af0abb5975acba8457b0367d0da88d9e0368036a81bd40e1a070b8395c823c0adb426e213442b2525e64be52d407e342c5a5cf42ebd0c48100d462d22fd80bdc2f1e11ce0a4608b98484858b9acd837501c181cfc48ff7ddf317409e10e7b473f21d011b3c06d206d5037280da20dd7173cae8c87ff92fc03f0c3ffc0a280a26078721ee916acd8e21ffe4bf40787227cc97f8440b1375906fd1c348e1e46cf0369c0dd00dce737906ce46cf037288816048a623f891686d50395e08f41620399ad1be14fc054097db4bd719b912fa965fc86d203753edf997f21b481b7c4bad65d421b511b3c0daa06f5038681cae05d8608f02b7d15bc84dc42a8c11f88c5a2d588c4417611ffe053e053f12ebd0d9c86d446cf036a81c340e5725dd2182039688adf456f21ae10aa205140513033fc17b48f0e43dd21b1016b40560064fa31fc7e5c3ffc97620fcb47ff81450144c0f0e43dd22d5a36dc1761823d2d66679286d206df01ba80918845c5a442ac6822e2e3ad56352e7c96aa875003b603df8973c84b8941d0f1f96ab4b8b25aaa1231125e092603c1225bc19ec4a6f4304014506898091659b292388942e8adf46cf01540ecf412310a244b554497814580f900f9725b7219e014fe054102a1129bd0c10347f4369036f83f72045c55632225c94408d9e0378837a81c3409ba456fa15444c5c32a919ec4a6f4e5a21ae10d748cff068301a881a9c06c4068f81b24231604b804f99284516b40a2607b530bd464fc2b7d15bc85514f4d060892674b5342a03463a5a88ce79a2a41505a31c176119568fff061381858185c0c2f030c03318198e0ebb077903cd81f1e0faa03f802f28179c0cba065f03f6d69ca04b8255381e2195c64aeb258b12aa2597437dd0df88d9e036801ba625fd2cb10c252b9209188cf60289027cc9622b9b8080f22eb90bac86d202e1012b80da2070a038601c380930caaa03742209d1b3c0dbb8b8b0678053b815040cfc051202c802d6822f0118808be0462c9346cae6436901b440dfc0700038c81c780e720b1e257d8209d0aa40897057da47b5563410010844081644158121111bc4aef07e72325811ce0f774268050c82b082d29192e84d05b5d060825722150468fe86d206df07ee43d4427cda40428680a7c0a7f029c814f095504ac4430404079737006d205d721b441bcc06f6038501c300e1c05c2255502b7d15bc882762e2a2bd810b406de436801be8139c098b136d048c480f2e6e00da40bae42eb21b440e14070c0387017089554082762e2a36ed1b3c06e806fb8e39c093089e605cb03d991f9c85a8067b40dea2de0225d56342dfa467c326819ec0514246b929dc13e634910245224592c5a8dbb46df236780da406e810c98d1fd1eee8608050f012310a2809f31cdc129dc6922344e448b2d0e42c5a88c71acea36ed0dbcb5b208c4019491b3c06d006c521ba00e4234424340812441a8c06a906b54490836727d8c09148916621ba150623fc17510a842e9e94c28516074f83b680f2007be24caacd310a84356a436901b440e1c0e5683e34a5943b803dfc10fe491760d8215082786d5aa0a21295a08803b1a08801e0a94a08ebf03be01e781f2e4997932b048c4655b282d0a340a3703a801db01db6079103e40249809280cbf025c128386c8609f394730b5a08bc045f24cf421580858112608b9344c250aa29fc65fc86d206dd036f80e480e4e156321171112e4a2046cf01b801c344a2245bf015400ba88ada5bfa9177c457528485bc21e0a0d9c0729250ba209d823c0e1f4215036a81bde13720d9c072966614a11428a01e0916b5283e62bc90d665fd1aa976bb09ea04f58d90ddaed28110e920766025c1099916b436150efd048c443f9266911760461023103a2c103c0927025c127c81d8e8489437321b481b7c0ecf44f91fb985ad027cc2310118b24f6040224f2c39ed1cfc8d9e0369038681cac411e936d49d04394a1ca91cac8d9e036801b481b760dea070d01b701c2e10d264c98117111748eea445722bd8934e27b3671d411e24db238691c36870e46cf01b400da40e4607030389c1b7c0706072704349932608ba4fdc817590b820af7077522bd855e649a71f798a8682ec22b7d15bc855105ed21580181c0eea64d3813710dec86d206df0434915ec22ea144c0ed644738233e0e6c1001122eb7bb0243246ec485c10015aa637bb24cb0816825c3454868b276f8346412e1ac7c4d660dad24cd0a80d15e19568e4e073f10b9c869419f019f6ce8a823c492f30330cab5037c98285b50794a4c2a2da80b603eda0f088b5e1e170b0f3c0b06d1197cc27899920f6b828a180b8200275585d7c110016d4b7e60848266a0c18496845b507a4863d0292e4805072584d006d2037301bd00dec0e561f7e8d139122c84dc613cc8dda49a07a4844b023dc413c1b442178757e087c286f1f7ea75bc0da406ea038301c881c9c3045617a2c4710d9c84990ba801130173c0d9e1136a3728fe741470b76416b2133427c84e7d236585ed099a1b3c06d006f501ca8823c13720e528e56472ba36780da40daa06dd81ba80da85906097018755ac14936048b2c50c91f0c4b21b94c9101b9d04b8807942aa84cd06d184f10fbb458b0fc6a11f05d8a49422c3c92552486147497b20b1444bd1f7d4921645f22c681f7c860c05abb2aa823d359da46207e486e5237391b3c0da70367037b81c3c04dc631bb17482ec21518151c07d203eb03e7984123e6e1b3c0da70394837ba47841b390da88d9e06d5037a81caf23c2122e868e069b81a7891b41242188e0b8e0ce5048c44b3025a824c43f2d19548b4f0e6133709375923c11bd48dee46cf0369c0d9c0dce3feb05d853d98695c4dd42ebd17bc1402102e2dc6446b811a885b4b8113b3d0adf456f220fcfb44387d678e8daa041f037bc4dd440e1ce3427b9bbec2d5e133426ee0fac145013e6b7e60bb08cab430b030bc198e1b6947132cbd438a4176119568616061783eed162cdfe20e32071c058f8599875d03afd81dc163245f41632175c32a914bc05241b0e0cb682ec232ad18bc063206330319c0c68066003b003bdc1e760f9607d783f7c17960bcf032e0197891500fbe430602d5dfff41231159444bd03c531d2511bc47972444238690e1c8d9e0369036dc0dd00dbe0727122508d7a849842a094db824621244911884291e3ca11690a820947175d13a4022d222e913de22ba0918c838242e2124490ca09f302462313c203c86d2036881b90104e88fb4225022e91b7686de46dfa36780da00da7038801be80e640e4f02eb22eb98c6805a102520187815b484208c430b5a837d081704f9840793b1006d2036881c280e3844ed8be1048c6429a255c12b405d64727a369c1b7e09f308b9048c424c21ba10dd286ea46cf01b400da406d906dd81c801c960dc7036881759175cc83b440b810b008523c79456d2116913e51d2211f6882742d0c4ca8246219e014ee0a7b053f815040a24481046cf036ec0e100e360725811711174bc7904ab92078093086e9436801b701b8e0dff047d2e05045741231128e044a044d012800ba8882762768367d155e06d0056d2371c0b4223ee091886ce06e301ba01bce06f806fb837f80e200e3a073391f700930849923fb8209d274808fa631a01f9116b4058820df227ac70281ed2189e08170216010a410ae3c79428501b791ef4847e436802d190dc20dda071b82e7c0c4c44cf0b2181ed1148c0c4a23ee81f9166a2089a297f05885cbd0400448ba12311296049104ab8256808b886de46df236fd0da006d206d3836ac0dc206fa0713838dc0e420732037b0393c0ba8c7b34211023dc11ec07e847bd22d582ad691780362233fc19fc068e040b2462c0920846409090827631bb1eac0fd088fe45ab0e05081bc1ed2189e0b46423e02b580ae247a059a88225c15f68c3e44c31131862782e2d0c3c059a58e7020f8137c04d958b889a78246218208eec8a7f02a091e2d09220957235e811718ca646c96f07477f470d21c391b3c06d20367036dc0dd00dbe0b208117178f222ba8ca646c90413a1b3929460d9e0378837a8131626ea0918c760424891d8415bc842c23b5236781b760e4b05d72251e3b143718274808fb42d0817591c9e8da706df827cc45d510f438751d7913e71af609188adf456f210b08ea28d9e07258175912b405a1024c223ed24101ba6091886ce037403858104e849862de01078893c27ce3a3c2bd8228d1c790d9c8d9f4368a36780da006d206dd838681c960dff070b838ec0dd4101e422e222e90cf00a77053f828583b84472f422607aa824625b44093087b444550256c13d605a402ea21fa10ac80b56056d22b7915ec06081c9687e482462313c8c408678053b829ec14fe0512235391af48dae0827632991bc80fc8c70046dda36780dd00dde06fb8399c71ce0498431302579899e0b9603f422d59c96c123108b888aa042b022ac093087b44374a27ac0da00e3b05a506aa516ac1fa28dd2045c4fdc8e39d08540d9e0378837a81316136609188dbb46cf01ba01bbc0dfe1c7381261142c095e47bd22e580fd0ad4508c40239c22f0118b5aa9048c440b91b150aa40897056d222e91b768d9e0374038581c74049850df8564830402b7d083c04203ab50c4f22d721b790da006fa039901878639c1eaa09188e1a470da1c391b3c06d0036901ba01c6e072106df039380930845c445d2e39d12b6041e044b820e80ba8859a1717048c4248812648d248e1a4387236780da40db70374038e81c8c0dbe07270590408b888ba445722158128e0b4a8923091763268209d8ca64681022e222e91156089a03da21f910b1009eb062510a9c09208a4a5cbd0dbb436f236fd1b3c06d006d3837dc1bfc0e3a07230399c0e120e370727828581ef4c66259a8913b50b8007e44463817518bbe0b4a03f422d5811ce11781b1c229ac24242d688cb885c202ea3177c16942e6e189e07e4455782b6910ac0561031301fa1899edfee0c100ade442b0216808b891fe09b904140225022e91b7686de46df236780da006d206ff01c401c740dda037d01cc80dec0a1607bd318d016b44635430402b7d084026ea22f118c60b84055202b893ca82002313c0fc8861e231102529173e05a41d8f0233c6c7087e8440b229ac11cc1212107c09cf0f550400448ba1231203c93c0036901bd80e00070a038601c380e38071e073b915ec19ec051222c102d688bbc8491024c8762089da45f0420a0112811748dbf46d38393c0bac8bae42e301290150c85221d8f020590ca486c45b21233fc108e08460347034982316776a104ec5ea022e222e910ac089a44190dbb46dfa36781b4e0e46072781759175c85c2055782b690ac22e6e122e848c62d6916f4104ec5c546dda36fd1b3c0da703740393c093085d644a582e58095c07e8450b046201ef4918b0248245e011ce4f2208b888ba5c73a21581b3c0ada47258d428557d16b909188dbb436f236fd1b3c06d006d381ba00e420e4f024c21759175c8b96899914bb0f55335103f23166408b888ba62d322a9e29041231104eb8e74215022a811560d9e050b81365093094b1436c8271c228c1231189e0dbb436f236fd1b3c06d006d381ba01bee0e6703908393c0930862602eb22eb9172c095b025701fa18998453f6ff70608056fa2b7909b889ba442d01080413c28680a72453e62801159d8a8e457302d407e88246216911694856105cb0209d09308588037421f911b3c08972327048c451303de919ec40de03da274e00bac8bae62a3915448a3e8dbb46cf01ba0119e450d424c212c4172c41cd447387e883d5260591b7686de46cf01b400dd00df7073381c862a341266286c1231189e049845cb011580c4c44cc226788278246314510dd086e946cf01b401b760720072581b7008b888ba42eb22eb912b6445444a38182019ec4527206f01ed130e61eaa8a368b5603f422d290ac20ad60413a20e82cd503786c7007b44c1b07e485c5a16a015ec183603f422b690ac222ba897e8d9e06fb8399c89d8849922800245d144c0f7a467b02d6822f008cf032921b1119fe068e08c5861fc2484182015be85480513033d839688b5a07bd21ae11aec88cf067f8341c0d6806c406b382c9d193e8c7f0b1d05c03b4f048c4627812610c4c44c7436f236fd0da00da703908393c0bac8bae45cb0256c0fd0c4cc0413b133e26c42d59bfdc16a0144c37ff07bd231fc19ec3596464fa67c0e5a427ac0f68899e13cf081702b204dbc15b485521717048c422e222e971ce895b0455010780b48ce3a1b760e4b203705140246311350cf00a7702a0911b188ec09164463911fc2c5a8dbb436f236f91b7eb21106cf01b400da40da70374039180e422193072787f4c1ef487e8450f02d3c18fe0c9f43622362919fe06810347035180d520d6a22482124409440b9b0ba90917424622ebd0930c43544a5825680828049042ea228e816ec0b8b428022ca90ae405f1153f048c436721b451b3c06d206dd81ba808b8c2491175048c46e521b991b3c06d206df011711174bc7904ab93a48245237290dcc8dce46cf01b481b4e06ce0374037f81b7c0e1e1a48828582c82045c445d21f911ef487b4450f027ac88a8860888a30adf456f21079a384dff10d80868103664270a225827ccefd510dc887c0916621d8245913e6048c4b16a76201b7e849846d382568ce5c1b990da409f3203d06e846cf036ec13e658b60d9c90b76879048c436701ba16c7436ed1b7c8d9e036901b380dd006e60ffb359d9bfe21620399a426f06bfa1b010d84c2a71984833fc0d020d070693035980d700d8606c7836681abe0d6a06bd01b300d5009f32202a29f8725a85a62205b10250a281e1a1ffe05141e1d42aa028a430e831309e784f707b087ff90ea414dec3ed21aa10ff512dc04b81e1d048c4655232ad87b085b802dc81e191f948a3b065b2ac240f72847a10c2231dc147488ee0800891745d7a32a96ff6c394065b230dc0a3c0ccf024823279171e063e02ce02559178e88a6040b22a7861fa2bca09188caa47ff90eb186bc07b147e5aa1bc4dd642a803dd2293c08f4048a46e5236780dd00dde06ff10ed0445a0cb661dd819c9447685c6024c8126108ac257a175e85d8463b885780a188bc744d32baf8655232ad0cac0ccb0665232790c92215e190d0fff078730c3e1334257c0a64435421d222d5dccdc3ffc86b6c39d43f4a3edd86348b1a64090fff21af01f710f62c3951bfd83f2d4dd70da2169f0e4e18f4b71e19548fff02c703f2d0b20437e1116832d9561207ba4527811e809148dca46cf01ba01bbc0718071d03918163d0df6186e6abe122e8caa466d8195886e60490511da252c18ee0b9a0b49091742462126409340937024c2115812bc85c61592a2a6c2ca43ffc823c435303dd2133808f404dc4245237b91b4e373a84ccc2aa217b330a87ff83c391dfe878603c222c6839e8d3be0b4c194a1ffe392d42d310c498652433843f4b0d201f6ec31a458d33ca856510cf5175e86221116a2f1d186e0bdb02a5017c912ff0c36122ec30c0248224dc5612b3fa16ae05d847ff8d67550de26eb219501f710f62c11e13d9826e917b489871e9d100866150dea437b237b91b3c06d206d381b380dd00e4e06e701229122c8b57218d07f4dacec123119568fff05b7816e00fd28fb7458d05d487ff83c390f0c42aa05ab878488aab9af82002245d129e094e02c322b2c655a8ab6061b10b0440b41761189f0856161e42fb42a0840210b1309160b1209f302c401f6985d6aa3684d2aa363f225d46091886ea06f9037e80e0c07220727039a855e2126219569cd41cdc0de510bac85c1276f0b5b05ab0fb682c61cf485d7a1a650d348cff068301ae00d821385178f05d8440b820fc0adc8c0b0ac90a7f080424f9959b42ebd0bb08caa43100311c0c440cb645e3a363d17b60cff05ed21b100ac0099f064f231dc607c13042f942ebd0bb08caa4665832d9188e0c56430c830d8178e85fa05ed22a98130e0c6e17e70c47347d0caa466d81728196c8baa461b95ff858d42a684ddc28399e5b7fca1040caaa1522145200041231853686d20375039381cfc100802eb2cd8d6a2c1b440e1c0e56208f0d43d6a2c1001122e8baf46250291814de89bb09c38275d09d4881644538132809208bc7449f024ec186c0a9e15e5091746552327984f88a5a05250292e0f3c2ebd270e382209d52e42137506f6072b06065823cb90a0c5c9054061b030dd482d04e99a2c33f90d088cff0685035fc1aef07b614feb7fa0da2b28383f741a8433c029dc14f60a7f02a0840210cfc067c067d839ed0e7c8e7e43a0236780da006d206d5037281bd40df3039881bf00da20dd72121a2c3c84504220849104a03b1710bc19b60fff873b405880fb5423c43cf01f607ffc403c0fbd098604c3aaeca11c23cdc1f563ffe80bf422744f5908a084583f2603d721e500f4890bc0b282cae90b18c5ce159442295b1d13f8997cc214a11205d882ec3084c8442854605470fffa0a3508797ffc363a674510bc210c212007ffc4210458d359f976f8fff884281e120c00189a1634cdb20f2007be1fff406383ca01e1150de219307b72286dacec735a0e4c2c599d741a390d20ade0067f834281afe0d963b230696035115a6869703518ad34c4bd6fcc31284eb412310d9c94c949282367812b4a1ae18940a4a13af0caa4fc8c1ee83c801f0166601f0a0c8232da398c2ebe122e8caa4537a291c0a480490465b22ded57a4afe02004336c18f60c47655f0400448ba45e0090c890b4239011c0102c8464246f0794458b0f2a867f21a090d089e3c467f834181a140d7f3c91051208bc0484836901b460e041c181c9c10d242eb212311956b2f64884a33b8bceccbe597f50479a87c33da022c1b440dec070e072b0bb00104ec11e1bfe89b7848ba1219121688cb046f923782ec21518151c0ada1f3709ee1eb736561b1f147309b509ee799f05d85fff1059d12f604be076501e401e6e079e03ca22c688334bc7a42403615826a010016c7409f3067b07ee939a806d2037b04fe10a720514051301df90f1c99da606f03c6982f28a6b02970d95d824e84240423819490d888d8e467f834281a940d1b206f9f5d8246232ad6c700f2a59c18740009e084f146652115819d605d64725a19491b3c1dc043740b87c24c4245d8296891e076f01de01dec0771458d105701d8c887e6b43048016ca105611435000213e6087f200027ee90da406d1037b01c381cac19da608f025fc82542b7a0bb0c03320a121518151c2e5307cda27cc10fe4f1681b48a1a029f014f0823a8b1a827108cf44eb0a260f010c37051d9aaf843f817613f7486d2036881bd80e1c0e56208f02b7d15bcc12a421002fc999450494136c885a104f0400420b145282ec3047815be8ade44db21550181c2f6a444a17620f800fba067b1037408008cab428a028980f088f6e5d8f067693128097f206f01eb980c4c0dc5b1c2105814d60531040b21e910844047202120212823c012a42078061cd39a81d381ebd81b79175c8827436802dd8112c06fa19092273d19b6538a175e8b0f18e882f1d186c0c5643292311c362c86c446c72c84919fe0d0a05bd8346c30b289fa090909eb3553042e028a0d95c3c241761807c406444f5027ac0a6c052e0298900f00f800fba03d721e918176bf2c5c04ac9882178858c06cfa1b450da886d00369036a81c8e312c472b8c3c120ba05e466b74039424622ebd0bb08cab5e2f874b180c48b0f1b2baec78810886d206df01ba81bb60df206fb01c181c9c0e7e2046833297b5a985556faa332c147e06ce429502e78362c0d9e024c237a80898245a57152b165118e061905f704a9045120c5648d68bc78655a336c196e0a560543228f866468b760c4a3212836881bd80e603efc495202ebd80de0bc74200217e80c442dfd426302678099c082747b72105018fc0816455f121982002313c17b60c3606132455512fe0986091fa209d105cf25e1935016e80781f020f5c87da44f7bf85a01e0fba8200221181094161a807807c007dd033d813e64048201cb012c39a8101e4369038fc725a07da5cdc0ed3c3d2410b82178c0446f2d0b0f02c601f696abe194a0da286d2197b2442514ac5e9e725a3c2a8070403b458d40008289027cc62681e12806a8b1a04f9ae869f8e8287c3c242ebd19548c5f0318819640fb00bb605dd81f7916344000450d014f8804284f6029b014c47e54193a8006842e028a01e2519ec064e4362236291b168cff03408341819fc068e06a5034b81a8c06c116a98462c68ae0a2607e3a1ef10b100c5b46250b3b931f40a5a14170cf603272d909fd0c27cc10fecc02175e8caa47ff82b287e4c8c5e062f818c00c620658032c83afc0ec20ef603be01e781f2e07d807eb81fc0176c07ee425c027cdff2c16319e4414400800bf301fdca19e014fe1008473da39f91b3c06d20329237280da206c44363233fc1a0e0cfe035b035687f7e3fc51fe501e25245885897e812e791abaaa1bc161e114d1f9f0ba61ca081e255cf239d21fcd0fc782170471c0f12bf9907e7a16c1437cfe0419ec065243622362d0d8c8cff06830341c19fc06b60360835687f403f945fd42471dfd0c10010b12377402b5220590832122c028a07899ca081e250b600fcf5fcc816248a6c162981e410010b1205590567a7b242cf4fe41085c11c716fc8789820021624231c377402b523d9d102c8a9607e3a16306ee4058c19a5b54082c60226dcdd4135014543f1b03c4afdc1085c117f442f810c819fc8cff034b01a887e8e0f674d11229996774fcf87e8e0f675fa422c3c0b180fc746250fd44231c8a5f0533029b87ebc8cfe467f81a580d44b3ba0800bf44467f81a381a6e069e04dd84e1c13ae8816445382a5827ac419e08008d7f4360a33fc1a0c0cfe0356015a96ee84f7a72e8b96209d0fd160b186b367e581ea608008d1606ab012190ad4b774231b10bc436721b450da88d9e0369036a8729e073a073f0395c1f9e905d05afae72827b014d80a623f2a4f37308e42c6378886c521a041a5c0d4659dd0baf46552fc5d0c280c2a0d0b214d814ce0589587909f37e3713871335048005b5810f87e10c6b21ffe3d5907ed83f781d6e075c077703bbc0f320f8b03e303e9c0fd23eee0288399b8246297e85b8a24e31575812290930847604ab8209d112ec4fe0da206f6072b3d9c92fd0962949c60916424521b481b7c58b6091885214dff8129057fccd3c54343ffc13d409eb0535814d80a5c0a6703d8a3d397b843edc4217010f86f2a3bd51e1d048c44b58259c24c412310bb0bec0453b029e812d60967024c21ba10dd286ea5829036780da006d206f5037cc0df806d1072b0cae97b388be60cfb230180c001155427104f182462176119548cab47ff8f6fd0ae4089b1f2c229dc14f63e7f43672367d0da286d446cf01b400da40daa06dd81bb01bd40df30384038980df806ea0388839f81cae0571022ca11580930bcea07872b16512fe098704c302f690bf4099f026e2180009e284e20c4a0fa290b880cca466d8fa1c65b4252915fc88d6155d0baf432921b1119fe06b805e3a1868152e48fe189e3e6a022cab78c1b7686de46df275bd1b3c06d00369037dc0e5206fa037b01cc07802b2ba55738309909c4455609188fff022b022ac104e89861f2621b480dd40ddb06fb0f259093089cf45798252979d4046a1e1d048c5eeb0f8047c74845604558209d130c3e4c436901ba865ee8916091885d847ff81b580dec0e5604dd2136522aa09db05ed2f3a822ae85f40787237cd0842846a2219048c42ec232ad1ffe045956f1836ed0dbc8dbe46dfa75bd1b3c06d003690369c0dd00dde037c037dc0e520e7b06d581be80dcc06f6071f8383878028a86451f828f809c0115d46652126122aa04ce04cf013b817b487ba4413a17d00842bb1e1e49819491e1c86c4446b87ed419fe05b607e5a352809148c7f2b23048c4655a3ffc0a70052a052b0f6b50da406f6072b039b87b38905d1d8f0f24c1e1cbdd9022ca36ed0dbc8d9e036801ba01bee0e7b06ed01be80e8404985e00a3329093224d244ed030ec0b8804d9466d22529130e6c56115609df0b6988278246232ad0d9c86d146cf01b481b760df3070501ba81cfc0459422b01261147c0a86452b0277819948c3b139d0fff028a0f35c78743ffc0fc2b79542c5010b9ed5432a9196c9aca063d819450d888cff06a5091412b2205c612bd04f0427084d986df01ba81cfcbcb21ffe0c4f18fa8cad01e1c85141ebd0f64d16368e2f46d38383863423d9a7b0704dc58bc09ba8655232ad1ffe0a4f052b01ee97b0c332a19548fff1ebd860591b7e8da707070c6847b0685380527876090f748ccb0c4a0c88465b432a919568a86451f8332919b618941ae68cb69eb9848c82462313c14ee0a7b1eb382c6c7ade86d14a51a1b4809225b461956981646dda1b791b7c8d9e036801b49eafc32ad1c5687164717236780da006d20367037dc0df40732037b0cae90cd2c5ce09703ce9458781630607632aa1e3f03e780fc80ee6079503e181f8c07e003e103abc7a4c8a77053d829fc0a820cfb080422e981cf6873e473f21d011b3c06d00369036a81b940dea06f981cc40df806d106eb8f4b113d60f5e47a5242f062e6caea73368512050f03c291ede90bc667d3d064515010017a0e1f0844f5027ac14d60f5e47a52c99064cc842e021f042f173328d9f46d3250700da00da7071d81c68163c30e0467f833f80d1c0816588724595bba4299cf84433d83e10891744f5027ac09ec0a6b0297014c414ce3cd91e7503c29087c31cf42d803efd582ab09543292462008d006c44248233fc114c047405c793fa9e223bd59e3e0f1f8735c381e07cf01f901dcc0f2a07c303f180fc007c207578f35914340cf6028a0e665763cf24e13e60c9a799d06d1037b039584010ad403b210a4f27a10cf61dda8f3181ede85101e40040207922f24a143c3c800804017611956bc9244f5814c41ebc8f4a4e9c0ec7879260f0a5e4b21b480da206e6037b03958302c8dbb436f236780da006e8037d0c5a00ca48d8a434083518793a399a026ca2f69133c2ae70413ac739147e75f60800897f04c301401104e84690211081686df05b4521f422ea22fed95e6c26802e09188cab44f583d791e948a4f0267074f9147e0a3e0c16033292da28498436902e5c0dec67fe2ca03c041ebd0e8b1c0f0ee782b901441e3c414483bf410a48904d9b00918bc261dfc222ec08c204620495024ac1db4077a077d0f1790cf005410804239ed1b3c0dbb06e503b3d11363c29045d23b1d085cd95e19ec3c511e2a8f1581d8eb99b44f5829addeac10f9e29410b8238c0ec75e1393929e19a10b813e639bd44f583b3d113608ba46df21b480dcc3c290763a217c22fe8680434121a110d020d06068501a280d6406ae06bb815c0122e8baf42c48c339dc8427cc736489eb05358ef541d9e8ec7444d810f8271a0514021f0488844d8ecf8246210400822088a044581118111c0496049701d441d7c076204f9822dd1b7686de46cf01b401bee0729073d81be81c4e074c42ec232ad78060cca5dfd02f6978080e9b452b0267c278427adccdc1704187615fa0bb0bbfa05ed2267c09e0b387429cb207861d0261c273417611956b9de44f5027ac14d6053602988ef010a8c0a8f076f01ef81efe07d203eb01f6422163bd8045d24f291b7686de45bb017041b3c06d0073d8389c19948afb466d94e08217010f81e0e8400448ba2ebd0b1230ce08baa33fc0d120d5b035881ae00ae00bc7586b29f850ab404aa02b4a11511ab4884b281d05d85dd9a25e812f6079003c883cbc0bcc05e8078d2eed1085ce71e738a6b360bb08cab5d078ee5d0c2c0c2e061781860198e0bca07b3243f00f50b148436901b440e1410bc045d21b790da006fa0713813990afc8afb44c302df85574ec8076ecbb8c428b01db0087c36570f050bc7586b29f85095411522178843e043b01b390da28d9e0369036ec0dd8070807130392c0dd40711073f0eddc20103b78580083d5dcd9c1e85cd9c3e59cd9c17611956bb5d1bbb8ed591dee0f9605e582f3c0cb8065e03da21ea9359a86d2036881bd80e600c9a06278d95c184c39ca428a07571707c123119568519028d028dc197e3ab10f5938f21bbb8e6e0201037881da78ea9879fc12310bb08cab444d822e973748dbb436f236f91b7e8d9e036801b481b4e06e806ef01be01bee07100394836ac0dc20dda037d038181c4e06f60707015c4746aba4b02e08170816fc2d9004df8332909308a571d5ca261822ae316d427322f690a78057a22e1042e064d3b18867f21a1119fe0d0a0362035dce594176119568c4f1d71a19881dee0bcb05e7819700cbc07b443d52dddc0b121acd444d81b48117486d1037b01cc01b7686de4613036780da00df7073381be80c4c3af40413a22ac133c2e0f429c89e785d7a26181374853c028a0c739739486191867045fd19fc8684467f834281afe0d770a3e8c568246217611956ba281d5c03cfd0f58089b1c790dddc737039ba445d236ed0dbc8dbe46cf01b400da406e8037c01c400e520dda037d0389c0dec09bf02b88e8d50b8205c205bf0b64019948498452b8eae562da898608ab814f09bdce39dd1bc12311956baa6428c81468146e0cbf03d12226c11748dbb436f236780da006ce06fb8399c0df4e84609189d381c79059403a6c1acd436901b440dac06e2037b01c281cac0e5a0737060d96a808dbb436f236780da006e806ef01be01bee071006ed01be81c4e073202b88e92c137c05891d3282ead74f48897044d0209d0930b8e704cf014a9c084176119568c4f057d215f90bec0bda461f2267c196e3a690413ae689115605ae1c08214a85cdc2aa8084038e61ccd0b6e824621761195685c102e102df85b200cca424c2295808ac11e01d1ba27997020889708a62188018963178026c0315917b48639030c82aac5f9c12311956889b1d1aa17040b840b7e16c80332909308a56022b02579746e914c44c3014f0121e09cf446d14e19c7e854785b74123119568afa45d5a15f918760cca45cb81261147c094a441f82cadcd6429dc14f6067c1d112226c744022ea1e7e87a239e9048c4655a36ed0dbc8d9e036801b381bee0e67073d81be820108a3703d621e8962e2b16d3029048c42ec232ad16de05b802dd019901f140fd603f601ec10f4c889b02c48e785085c08ba46dda1b791b7c8dbf46cf01b400da40da7036701be01bee0729071381bd81c9e057e45d5a30e814ee0a7f05ed245303ade915544cf8209d0c0004e2045584f29ce384f290a90458a73368ed773b739da2011398e7331048c473da1d0126d28d9e06d5036ec1baede2e1cf6874049b4a36781b540dbb06e50375d8e6432ad0f1407881995043e73670857134f06d2037b01cc0189e09f309fc226d91454309a732ee6725cf27fda147c272a1174936b6f290e4b4727a36781b4e0dbf71db08766ea705891b370e610f90c67d84dd4c0ed0b143aba113408ba46dda1b791b3c06d0038801c241c4e0571734105d85bfd0afa82ec21708113437fa278d3998067b36b9828a11559c0f0f0a867b246c82400e5d11d3e0ed7078f03dec1f1c07ca03e0233d8175e858908e30e60119fe0cfe035c0e61061962f1e175e85d902ad0ca902b4c10011aac0d7f02b5215a56ee80c5b490e815300b040b0718708816820022ebd72de84ba067b185d85d7a32a972b08bbf02f003ae80ef00bba065783ee919ec2d6709c2a35fd0d828cff0683033f81b0c068c06c5845fc26f4194672a88ebf181da1624755c2ebd727885e2077b0e5043ef410016ee23946040b223980ab8059e435b2e0386b7423380a980b275711a488835a41001122e8cf613cda471db804326870740f9a03b881f041f6e0fbb07df01e500ee40f9b067b027cc725807da42c4249b82c80e32d085c38f205b7212310bb08cab5c74a17380b8205c21c80a205c112e1369045d233291b7686de46cf01b4023c006e806ef01c400e520e27024c215c414ae1aa903d72115812bc8b3f0c3c2188018960c5745ed2186415562bee71fa8d9e06dd8e02845d41231195686ce0374037781cf638e70413a1261199488f721410e3e471fa36780da40dbe022e222e9112e089a71cf38e60d5487ae8eb8848c8246232ad3a7016500d66a2ead0da40b9602e501b440e140cca4c1b236ed0dbc8d9e036801ba00e200dda071381d08093085711b5c2226871564f1a09188cab5bcb2e27971381d380b2806b350da406d10385060d91b7686de46cf01b400dd00dde0388037681c4e074202b88e2a46d708bab444b82e580b940afa424c23329107e05201295048c4655a17380b8205c206652126114ac045604af223788e0c462022f0d64670ce388e085e21b390da28d9e036901c201c4c0e4b03a081ba80e220e7e6d71048c444b81070106e386d1c4202ead172c05ca1c4104988725a481c393432ad70ec8d9e0388039ec0ae20cca457d214801c54894a46d386ee8655a1bb01c4c378544a521c490a400da7073f8cca8374237591b3c0da7071301c4889dc12310b9c05c102e10e17d08ac04985bc306ea9c2e042f14c08e11a09188897020e022dd1b7686de46cf01b400dd00dde03880389c09308571057da14a80c32095e48f002cfc18ae862030f110bc436721b451b3c06d206dd81bb00e100e26037501c4460021e927060885f02190e0cc705604005c0e88168200210245b28dae60800b82c42048b651b37ce0a519ec0589660537606de70400448ba1178117c2d9408bc2d9382ff099a85370462d27e8dff20b14caaa19fc86824342233fc1a0c0d0a06bf81b241aeee04e099ce04a0b12ce16149e142a1b3c385a0df00df76c730cff0340834581a3cd63a11361e9213e60a2a1730241751cac8e574369036a8205286d42179061205150ca7842d0ade82c42d0182c42be48557217d82bf4df6cdb4cd8e8145451ee6fd086ce4368a1b511b3c06d206d5038681c4c0711072b8537c0ae26da6189e08274c1b222ac1b768dbe46cf01b481bee0e6703870279929b4189a1c4e909a175d09ef306d05d84655a21fc6f701acd466521b480b8206d1037b03958104e98364455826781b7686de46cf01b400df00df703880389c6f7409be0278214e409b8a7b326e108ce2441089b061d9516852b0176110fe1acd436901b441cac08274c1b222ac133c0dbb436f236780da006f806fb81be809e089e744df2312c566c889b05ed214f018740987139f06b8435d233fc1a0c0d16068f921e89b087ae82c532e6824622eb9242a8e4b4727a36781b4e06e806df81171117488aa23250a2a6f030e7e4369310882e1015c49e34209d202836ee5dbc0f3f4d66a1b480da206f6072b0764120ba317809b90e7b4b2803678da9c1624156c15a6669642f219fc8682467f834181a2c0d1f6b1d0400448ba315d5ace0d7f4360a33fc1a0c0cfe034701a308cf41001122e8a6e09eea363d0d928d96467f834181a140d16034101a408cf4123119568c9a1b25016406e748b6f02dd03cb81e5e07d103f503f5c2178b64e036721f811b3c07a64384038981136057e457d230e85574dccd1d760ef2079b03ea80f1085126de736a91b980d9b5b95c1001175e85440545045842b4410016e328ebf077b09e6d0f1286c446c7248b119fe0d0a04670232c19fc068e068d8419d6de8205a175e8caa5b56adc2c6e1c8c2a075d01de00fc4858a171a31679b2703b981d5cdbce6e0410bc4368a1b481cfc370343b003bddb79c4021b76c1d241d94dbce0d888d8e4916233fc1a1408ce0465833f80d1c0d1b040b2124123164f9e0800891748be048812310119c23830baf4655232ad0d9c86d159a5a36780da407080713038f81c960741037501c441cfc0b6e5b5c22dd80b820cca466d8db210c280c2a075d01de00b122e34062b235fd0d828cff0683033f80d1c068c621d36b94535814c40ca492ca4362236390c540cff06850c0ec19fc068e068d872b98874d9b83294123119568bab45cb017280ae20498466524f190a401167155d0f0f1b2703c296ce2d93209188cab46278286814ce05120ee123c180f14077e077d83c3c0f1210bc5b2701b391b3e86d14785236780da006d219e4238981c7c0e4b06ff81cd00e8806ea0388839f816dc90081b3d217380b8405c1024c2332926ac047c03248143119de84ce02688c4e824622ead172c0571024c216243c8c13c642a4056a84f5b66b9888890b82c4ae9b82c49dc099748efb82c4b03b83c401e280f0c077e077f23bfd217886ce4368a36780da40dbb037601c201c4c0e4b037501c441cfc1008600336420ca506c946cb233fc1a0c0d0a068b01a080d20c5160b14303b65550589167b1e0582d302d6c3ab0878803c501e180efcb98610fe1f060d888d8e4c18a33fc1a1404b0067f0346cdcd421fc3ca426f8278462500ca48917465521b111b148d8b46c7233fc0d020d06068501a381a9406cc06a78346c2316361c065b2149018f60a6f451d0124108e00484427e0506848ba28ec186e066845bda0c6870fa36a86f7cd7442ec4162075741001175e8fff032921b111b148d8e467f81a041a140cfe0347035a81a3635f045438151015160754076f83c981efc07d107d323ea81f5e07ce4593a12e00b1409f3046783e691e0c887f6b9f0fff04f9816201dcc0ee7079503abc0fc28f9e03f203ab80fc00f8607e3012e06bb8842e021f03c29119e48b26bb2b5cf02c487da8e4dad74078542da80a28344e558b2c73914f67f3a12f64e2a6b92100209000b6a6ac10caa432b028ec16eec84a231608cf0ced26e690908841628a70400448ba32a90cac0a3b08082291c0920846805bd024fd0a0092ca441781868261423ac0abc2cfa1ffe2a8d45ad02d3c5a8a879603e803ba80eb20fcb47e703f280fd007c404b78d6805af8d5de13e6d5826696d67a6aeacc320b103efe1ffe303b1acb27815551a8b4f058d0fcb87ff83f996b2434441f97358d6b150fb65ac7078499a5ad6088c5ad5e8f02aaa350880b5166b0e35855a220eea9a220759828a2b369ab8255b468de06525546a2d3c5a8a879603e803f381f9407e803e2025bc6ac084f81e970a7f080424e9d09149d7f1cf7356e5a2207d09ab62d1103cb450e00970d58e09188cab43750393820d48b6f02dc0ba79ab0ad1103e24d115aaac14519e642ebd195486c446c5a33fc1a0c06b806c781b04613a316e6aa435465a220fce8246232ad16de05b803d8217511c968e4f43d3236781b4e06ce30e31029436901b440e1c353c15469e059a7926e50306cb4433aed35311a9b840206a1834441f7f0e7b5741836781ebc8dbb0fdc8f3f9a97240215d06d4466a4c062e461b030dc5b74222045ad0d47d6a2c1b0556440d0603ba0362c68de0f0b59852289c6a229b9405d722dd85a0286c05591a1a040d9833cb59a2a14c957a43d7d5644b4060bb08adf56c20ade82b90d401a84c2bd85d74d3b113e6048c4655a14640a340782428a043bd97ecce7869f8b34b428b34ad9a762145868de956d03d62ccc113dc072946cf036ecc1b460d9335e9d88225f09ef3a59118b05ad32f19a728d32068c68f8f03f801441a64c293caca41761195689ea04f58d18d1ecc87a8430b030b80c300cc618a42226c097006d2156321b441b7686de46cf01b401bee06fa04e7229ec0a700a3e087c09e69a61215000a82053e027c0ce780f50ce960bb08cab5a31a309c0c2c0c2e061781860198c0ebb079b03ea817940bce065d032f8097034ac428a01e2119ec1dc068df0cf602462d1e00f108c9a1a4303d992ada349543672367d0da28d9e036801b481b760dca036e01ba808b8b1cc1a272255c4574d24468720fce45a786528246237290dcc8d9e036901ba01b7c08ba422e22268112e402a09d01acd436901b440dcc343768671f75036881bd80e1c04dc456f22b7d10b48f8e68e486d143690d1bd2ada1acd1ecd346e4ab6b46f842b082785ad0652824623d99306c9b9406dda1b791b3c06d00374037dc1c4ed09a09188cab5a2ba2dbc0b70345a19cf2175114fecf2a0a840a7e19e50ba79a2a229f8674e41aa0bb0b3a559dba29fc183c06115aef096f028a048a86e5237391b3c0da7036701ca41c3cccc20fd08b4f57c905c2175d048c43748389c093085c20250057e82462175912b453260914b3ed122d048a448b2cfb456443f3a09188c5b5a0ba37291b9686e646cf01b400da406e806fb8389c1c9c341f05d7217590b84049842570256c4f3429dc13cc84f142150209d0aa40afb444f87a882452245967bc8a7719f3a1b480e1c0e6e039c87dac18de33ed07e723258169e0fe74fbc019451fd486c447ff033fc1a6e0d5b026f015c00fe287f247f5a1fd91fdc8fef43fc23fc91fe687fa47fb23fdd0ff88ffa47fda1ff83fa411e43fa688274374215481074b9ee091886ea06fd07f4c13cc96430278a255c099c7fce0918b3d6436901ba81c9c0bae42eb217096c2c1b900e18070e15898311c0c4408274f91a11e4169e3f3a66d8ba2e667acd1665fe393a0e1cce121cfccea20bb08e1a470f2387d1b3c0da706d501b380e520dce06f78209d09148857111284dc89d286d499b0acd2c20108e7b473f236780da40e1a072b332d856d238690e1c8d9e0369039ec2010cc860dd0b3680dd5334b671b0d1f59c410ad8655a1e441e5e0f3e4183048c4655a2dbc0b700f2f07eb01fb00fc08baa458b0392d1c9c8d9e036901b380e52ce260ac82b6a66d8332156bb01b480e1cccc222e872d209e4853a09e91d9a3c790e5666610df7437e236780da00e4b037481cf973ecb5f19b241ae10d748d77467f834181a140d16068f81a118a2c3ffc09f03d3a301a327e1e0c860c65f504f81e2f05410804239ed1cfc8d9e03690386997ec13e03d141c396bcc1728172cb9ce162c2d761990acd2c0da4070e665b06ce4368a1b513fc08d9e0369036a80e740e7e072bae7185bf01540597c32ad19f40cf7199532f94368a49410da406ea073f0b640869432a91afe86c1467f834181b1e0d8b56150a2743270d7f436021b050d848cff0340834181a0e068e06a30362c0d501f91193d05d8597c888940bb08adf456f215440aa42d8a17b50adf456f22a993d34239d57f412310dd4c0f60dd40e4e073f0b9f08694123166180f9a5986ab9a5618e258616e281b480914891646df01c881c9c1fce0ff5a63e8306330a858d0b85d5a1cba2d768c32a90d6286b2467f81a041afe06c865f9051203062cf68814a1b480e1c2ec030330c5b4fb3862e85b50f9a821c821ec413c28f824c4b880884c36780da406e80373316896a9826ad09ac84004485a1219109c0418102d040045d7a12e8c2ec1001175eb2d542a202a281ef6056a46ab2356919fe0d0706c781b1827ba319606552cad49b9c1001175e8fff1955212e40974097604bb812f00e940764076583c781e3e0792079701e611e6c0f3b05df012e065788a1a067b0145195c4c9200a20cae6656e17623016185d1df731ce18fd88278fb39e238627839ed2ca08d9e07158b1b8339217196fac2ebd0ab41d545a0304d41930a3b5c64ec3294067b329885d7a35590d588d5a467f834181a0e06b8036081b18178e91b818b70baf585c2355939941ab2175e8cf61942245fd0a240cfe4342233fc1a140d7f0362035dc0c5c8c5b4328a30d8ad44144194144f988044c9e119fe0cfe035881ae059e68d0706ad01ac00d84c8b60d280d4e33d10400429b0299c44ea85490234819490d8886c6467f8341c19fc0d5a040b22b3d109415aa0cfc0a2a611d067e18472c44c85e41001122eb23e422f022fc08c0040202020c91909002d941929229ac0a620a675b4b1f7e461b018b91afe86c1467f834180d700d8b02891cb289eeac1d06c7c33d86342054902b52219d1a1c868106b50b2798b5ac6950a6c13dd58590363d0d9086c948bf833fc0d020d0606ab035781afe06b2035d01001175e9e1c05e3a15680c440acf431622a5815cc317744232e8f85d7a311c18f6065143622362d19fe0d06067f01ac40d7006be03608784c2054315a59e032aa1b768dbe46cf01b480dd006e65d19320605ed2267c09e4860009b90987157384e68725a39391c9e8d9e03690369c0d9c06e606df962f84cf022ac5bfa84dc430009e784dd9a9585d7a32a922fe885f0219033f90d00868243422c2c919fe068106830342813d6068806ab035781afe068a035901b241aee318242a501598178e8622062b230dc0aec0ae6065b2c3090b0885c908a90622184d121998e2adf984c3022584e7c12311174845c4455010a4093084a00911048c42ec225e812f604be079781e701e7c05e602f40b83d0da406ea06fd039f820101f2944f58b8581e348498429501158278420ac082c14020cfc0b6b1734a96185b8a25fa18ad310598c681524633e0acf5853a299c8b0c100110943177420b0c6550d708cff036207ca514ce194a175eb1904533878e9186c48fe175e9e6e461b1e3a88bfa10c819fc8684467f834280d100d5606af035fc1aeec602159eb17d175f0baf42a482b3d0ab40bc7461b0c4090b04315a5c4a1762080088674a27881684cf082786278ab9c30f4313c09e089e644cf862684c3022584e54c41d0a6c0a6762a30b675d19054902b5235591ab48cff0683833f80d1c0d1a621d048c4655a14640a342a1a09188cab45b7816e01d6c0f2f03e903f580fd8c54222c2c2e217548e4b4727236780da406ce085e258a8c0a045986fb0b831147cb8d61216b133090d048c4245224593f9cb9ba08b290db4b1504ce5b5b091744a581158092084594234016f0111e24fe087cb7e6080089174465011988dd4b9a54bf42dc5620d048c4375037c81bf40706039101c901c9c0e6a188e2c47c0930852a3b5d048c4248828f9678c32ad5bea8baa465b829585cae2e2e09208cb64623a1e08368a4f9987b41001122e88e62347090b42002245d090c88cb0a0e11ba836890bc8f2330b892c301b480e440e4e61f90917461b040cd2174849e0893082f0be5048c4beb8c31c55d6048a4fe72d8e836721b511b3c0daa039d0395d854c17610d9c86d446cf036a80e740e57082e82f69194e8c870645861555bea852a55e730d4175f0d1606ab0242d0ad2940b046f050d80ab00fbf4ec50f6f9867045ed86341a010d088681068501ac81aeec30e22f60cfe08bf845840800856a4f16856985b5a4e385d7a1ac40d702e8f178f0baf467f21a010d088cff0340834281abc06b206bbb0aa820022ebd0ad4856942a502a5984847939186e0caa4341298fd3c788d0603109f229747ae3785b30417573842ebd19548d5643562788d19fe0d06035c0363c0d82062e461b030dcee242ebd19548bf7031e07c9062b410010ca4ac154362211a48ad42ad80ab440fa60e49ffa1829011580a5404595841a1b480dec0e561823b0578378037c81bf407060735039f8608c8a86436721b51138e0d9e06d5037a81cae764219fe0d566079048c4ffd0c14809308a3e0226011651156305743690376c1be40df60383039981cfc2e2f5122a2a190d9ca5fa44c3092841b3c0b6605b581b80a5fc1b440dec0e560413a2618ec8417610dd086ea46cf01b481bd40e56082e8764109b889872b27105d2b3d2f370919048c4655abcb1196e0a560543228f855da2224093105490ad50400448ba3ffc080c080e0407811040884088602220247c1d16074903a803a9c0eb40eb7475d81d80080208071775a27a813d604f60535814d814ce0e9a474ba12e05fe6887f085e210f810ec0eab436721b451d1c8d9e0369036ec0dd8070807130392c0dd40711073f040206008858c075722d6d7bacc0041d5c85ac5eeb048c444d822dd08ac0571024c228f80b84094a45d7215f915f48c3a05958aae97a70bed514fe0539029e014501d1cafe1046782d680ca486c646c72341c1a140d0f068d810d02434176119568b5b0ced225fc5f6e165017ba83ab9359a889b0369022e90da206f6072b036ed0dbc8d9e036801ba01bee0710074381be8139e8c3b061d0332917b4899f0625826d913ce9123422b022ac5b20057108f62209d107e4f2a0b182f751d5d2fa957d1240212ca0858c05d303ab95eea85a905ad81d6150de3a3a1d56923b159b21b481b7c16d1525108ba85650be690b180eae57baa169816b62ed11d1d165005ab817615eea0eae4d66a226c0da408ba437b039581b7686de4eb7a36780da006e8038803a1c1c4e057117bfa30ec18741d8245ed213908aac17611956857e457da17045b2005f4066522f6914ac448e175e8caa57ac218a0186c0c3717ae233fc0d88065157b102f1d0d7286ba4340834180d6406c9167a0b0b8655215680c780b0a465b2467c35942ebd0d6206b80f1d0b0a85d7abc2d0c441175467f81ae0178e8652485d248cc6c5419f814541ffa17a38605908b884562947048c491da16301d5caf2a42d3097e85b8a258612c521b480de00df206fd039a81cfc2f2c452b02a19147c0498422b076b85bee095e4413a215d695412315e3232ae09188cab57850bc2d0c4006221788a15640eb08b5f12fd0b7144b1486d2073f03a285e280cca4c2aa28fc0a542e2f093105ca052b01910677c2ebd5e180bc7485d21528a2a4bbb435c4b90462b418a0186c0c37178022d7c0eb0854902ac82c295ce82b3e175e8caa52c521b485de00bc7435ca1ae90d020d06035901b2416168cb642e30336d6facba410ab406b1467f83558faf412e05d480cf6176ea169840160eab45b502d781d1c875842892be482891e058ffd15d29760a2b285dae8514074722d6d754cbb081d1c89f3064d0bb4020102aeb5a4f0e7b473f21d0150de0d9e0369036a80eb08dca06eb816a43b8021930ab5874e85ad9f29975f8eab975985d882ec2bac114fe05410804239ed1cfc8d9e0369038683032923b16d0a184417e42b7e13e6123b17540baa45d1a848002891c9b850d1e059752a145016b43a3a16b4ba36085c0cf6174caba7916b6043e1d1d043e0747214485b222e983ef3087f1d570baf4f4c8788c18b685694360a2fec9d4c2da8747448ed0c44055a16152e8b1d1d2db9122d2aeb56630cff06c793dd836901b4573ccb58429122d7a203d0e7e4b2821b4810ee086e24070896104f0bae56c805d686cf0389857dc21ac0874209e0800841a04178aef89ba06b1971004988653ab9b432a4329d5cce195211acb63a0bb08cab43220322d6a841b442fae962a0bb08cab431b031ac17b48c871995187521791440085e2e58848ba42b418b6849046bfa229c86f4962c814c28f854342419141e842428d30b1a1f370917435ca1ae90d020d06069f0347c1a74049044dd8229c4ebc245d0d1c0d260248211c04ab4b50026e42ebd1afe86c0467f81a040d6206b806af82c290ab40bc7461b10ba822609ce85358462d27e8316e1a14068422ff044c5c5b08cf13ff2245422ca2618c0a42c680f48844c16f109ce84678b2784cf0267d69ec2c9d090c980c1ad517c91957058903ca22c3c0b100f2a42e1022682ba2ab1a3b104e9e13d60f1a478ba4fe1147c044c117886f6862781bd80e604f2e091886ea06fd012610a54045613cd0917451d012410b9221e042380b7050c80b7ca50de40220bb086f6072b0695c26ccabad6ee411c826647fe8112c11665b58852a30ab0414102d040048c5811c012ac88a6040b2130408cc09064219020b8157e05f242c2230d82b847fe822cc277822cc11b848b41a395b6a8cff061b17ce8246227cc5a789008473da39f90e808d9e0369036a81b7606e006e50375c122c848a424c2b6e412ae046e441d04598623a6078fcf0ca7837421ba91b3c06d25b7b0baf435c02f1d0c80991e1bd4073a072b24da94d89f7e82462765811ac12625b18122a175e868e468fa33fc1a0c0d7f035d1da084fb0509852785098246232ad0dd40e4e073f01261273a2eaa395c8d174340835184ff417610da206f603870395817b494da460f02b790ac40c0e0413a10804dbc29a96c04241d0a68242a0a24b61e0918ad6b19570498423b08278369023b889441588413c3b190980676a243a1e2c246d095a0931056002b082f690aa8209e14dc13dd46c7a47fce57410e010f4209e0da40e56073bad5d85ed2123119568729472b236780da40e4b0375039f821a485d642e10170421aa126223c049521954865a075d01de0270a93f42317145c0437021dc413c4600a13c17615aaa1fb8432a22b7915be8c0b05f78bda8a1485d8846784848200221780862205a17b48c6a1995091743e001dc41d561242119e08e7063f8327d26ec1212169e0b5a1e17075843a7231fc64fc176109a204d0102d8bda95988b49d161e1109436901b440dcc091642452b4b809189d7b0543253c4c22c1231095804984ebf86e88278226f9138c116619ec059059db048c4655a9bac50de1f890829237290dcc8d9e036901ba01bbc0e3a07438393822128498447782e582b740baa44af22dfc1994ad080455022bc104e88d75a0905d84647833bd0c082d2e0bb08bda42ab1dd983172316d186e88b619548d7f4360233fc0d020d8f03660abd065b4100157d22ebe19bc32da1a5606a833d12af3150d0cb6461b92ca959b8400820022ebd1954ab521667a1788178c0c5f031803afc0fbca775032721b111b1486c6467f81a041a0e0cfe06b50356857c60fc742a482c9d159e856a4425020ac40b41001175e85101661212e812ec0977025e01d201e3c079a05df09dd8c05cafbd13d604f60535814b80a622bf1165923e380f80a77415f181f090ca4ac3b162c0f87963583ee81d5607ae43d22af8c0fb4aca85546aa1bd63441001122e86524362236291b168cff03408341819fc068e0693034fc1acc06b60349034b81a8c0d6a03608b1e159188469023402059092088a6023a13da848ba2ebd0a0089fe427d231fc58fa0490515b22e3c11d405f0059f22559160e315a0b78093f4595211201536130a1f6c858e163a236795b842ebd0dc00dca048b2231c08dc85004593a1050ecbcb10d166e0b5758b12b7046cf036ec0dc00dca06f5037cc0e400e4b048b2ac2108dc8a3f041d020f8200e13660ca486c446c5233fc0d020d660697035181ad4058e15b8236780dc00dca048b2231c08dc8b27428021050152e130a551a2c4015f1ac2885d7a32a90c280c2a08f00c5682ac81001175e86c44363233fc1a0e06b8068783568159e8569454b0152810ce8bc74212018f80c444866122e848c560aa1949118e0468036221b19122c8cff0683837290d1c06b80687835681b3c2bf60374183b832921b111b1486c6467f81a041a0e0cfe069f835281acc06b806a3035a81a1e0d5a0280227f909f4abf615fe83efd0b1c0549164f04004a01231fc082c0816442381090507c10010802080703ac2219ca0143e6916ae685608008baf55b78af5c551a2be542a202a281f349161159f2be357bd1f783ef5058c0884a77e9274e912f40151f2907dd01f6923c022710317230dd110417611956a6eb14378aeb42212984c0c3a81b480dcc06f6048b2122908f404790fe9a209d0dd0883a041f036781be60e4b05d7217590b940cca4665819b019ac0a8644e783d3c0a440e9707a30aeb81edc914e13d922f6c5ed42d5cf844100109188baf55b8236781b940dea071301c801c96091642452231c11de047a023c812610dd286ea46eb21b400da40da7070b838ec0da2071903890209d163c083a041f820f8570e8544054583e6916ae8b9e56e4a75a05ab817611edc9dc0064f231dc18f60c7e15bb2453817b48ac7157384fe5173c2d1a1954ab0843ed2332cee44802c1f74781656d812321ef60f8e13ba2b6983740377856c8126256cc13a74463a27582c60926c3e14176111de0b960245287211b948d9e070b01c601c740e6f058f02d1d18162b54442b0ac784af2428557941001122e84080204824780ef00ef603b8a2d5c568e8a673e4b1e054298819492c8a687e09188b1a0fdd24e9d3bf486d2036881b982c5a9d7b06dda53c4886472e427f417610dec0e560c0ca9eccd2bc2c68221286d2036881b880dc806e6038601c38122c848a5590ab17862da48b522841ee1169e4782091888d70ecb0209d0930842c037422b691b3c0b2e36cd2b1308dd05d84413a10b1510c205c107e14da056d2159111de047a0fe9a6248a5c432d918f6327a19568b8b2e9907e649c2a3dd9536406c1463f93a989c2aa6c88f041001175e8a8a054583e7d1ed68b4f063f855ad26da167a186e19a23fa032ae0a50325e0a541dae054322ea93f8632ae4b902f6a09188491024c833d956e4176117cc0bee1375091646e5a1b990da006d206ed039382ea0252a09188cab47ff8aa490a7004a10252028f80a40222c048b237290dcc8d9e0369037dc1cf60e4e06652ab151e9c8b1a441f0b1711750fff156125d407a743ffc1e9c89174655a883d17548b0f06758aa34554a89eb02970299c0f420f4b474b83b381e7e91880278a133809208652426301e8111d406c4463f844cc507c1001122e8f46154e21018101c091f075f87ca4755c1e840b1807a9078b0aa4c3e100fba03ed27334f9341de0f92c98f14e3429ad14d7aaa2855160b571f6d05a929af0b4f079583e7c1f0e0fcf15418a91d541427ad5204123154f084a2048b237290dcc8d9e0369039ec0e0ca90a091885d84655a313c549c8b16152a0a904150c8e0a4705a1c191c1e8d9e036801b481b540dc6037401be01bee0e46037d01cc80dcc072810c98245909148baa447fa128017368ceb065b8590d4e5432ad1cf6a1f246cf038281c967f3e442c0bae45432392d0a440d9e073daa3b858788858150ca21e0ec4091685432148951dc3d7d1e968b1a0ec125130e71c1231539009164245211a8094408d602500a6c4536429de12f72108808582a2745a787588655288ed0c8206423b910cab54fa2295819948ccb05a7aa1e856f22b690be82abe175e85d843dc228784f6485d905ed8a7f81f7e8b160a2604349223e0bae43690392d0e4c86e40387039581cdc0d9e036802b7917b4863a037c037dc0e8406000898026f90efc100115360c36131f818b9102c86c0426081a041af417ca169e07b847afa287824faa9e714eba3efd1996054e13d9230d8098268020bb08b16086921b480e1c0e56056f22b690be84d6a19569022429481b48199487240727206c82ec232ad189e0cca467702ea91c96872646cf01b400df006fa0399026fc297ca6c209188cab46e52372d0dcca21e46cf01b400da40b16037c039180df407320727081b01994a007452b0251c137e24a953610b4f0fcd0b4f0ee90b4f1e970fff05a78fcb87ff89bac50de28ec423c811e852820a8642910a5e81fb407ee075b83bb80f300f8b07d301ee95332293c4e3705d847ff811a8122c8dcb4373237390da006d206d3836ac1b7c0e1e14c00a569161e058811d081f850fb88552044f0536815be95a708430fff04f581ec51e9c844e04c322458655aa57d08d4091646e5a1b990da006d206ed038dc1c9c296354b4a2e180b800cca4675293784a522ea9083c05a202d00166149bc32ad5204a8ed06750cca8655a9d28502a8cca45c328378235024591b9486e646cf01b480d9c0db70374036f8514a8cab47ff8295819948ccb138da32a91ffe1641458b81f8544768c7b063f1dc8838329d210da4046a037309168655a9d2850860cca543528158b75a2c5852340cab462783329502a8b860235024591b9686e646e721b400da40da706ed01cc80e6c074207270387812948baa4227016844f280c3f031d0cda8655a32dc14ac274a4235024591b9486e646e7236780da40da706f381c601c74200746f704fa90ac0056c04d384dc8655232d9246260ce51ee8a5613a5211a8122c8dca4373236780da40db706df28a58655a3ffc1994a8154235024591b9686d006ed09c6d170c4fce1956848a46e52372d0dcc8dce46cf01b400da40da7038c038e81c8c0e6f06ed038dc0e8407060727037b81c3c0a8642910a2b9443c8b0f14638a3341994a81545c328be8655a32dc19dc200742d22170058f432ad18ee0cea06652332c170c0baa42e30a2f508d44fce507a05d853ba09d684eea281842ec21790192e8a4f1457a27ac1894223019550b570f5d0fff07ed01fb81d6e0eee03cc03e2c1f4c28a44e37044a4c2d288f145089d2940ac32ad08d4289c05a5a33b85cd417611956856005ed2a25519dc249a0b490cab466522e680b488b1e45c3a7e38655a3ffc18ee0cea06652332c50d4846a143a82c7850f2094a42e201f8550f48560064ba162044768a4f04f587b185cd0b47841d8455409b28508192f05d845c389f8c154e0bda42b02824873da7eb51b3c047906e5048a82ec2a13c09148dca46e5a36780da006ce06d70381c0e300e3a0723038dc104e856105cd02d1d163c88d605c389f8c17b4864a0303014b11156216e08f2047a0413a1b391b3e8d9e0368037a80e080738029629ecc64bc1d050e848d9e036801b381b9640b2170c2823141b812291b969b95506b047902d1260682ec237291b968dce510f236780da00da7058b01b380e120e1e0413a15844f280bda4557818042b74176111ac091646e5a37390da00da7071b81d081bdc27e305ed218040c0c13721956a7dd0245237291b9686e646e7236780da006d206d381b380df00df706fd8381c1cce0e7b06ed01bc81c6e074206df037b8104e8cca47ff89f7c4e368b8613f90252911ac26f5442b045982462313c0940044c04df09f904dea8ac6042b021680c4c04f20296227d905ec768d22ce0c6e166d062202ad058482b08164137ac12310bb08cab47ff811e408f408274fd681b391b3e86d14fc4833291b3c06d003690332c1b760dca0378837a80e100e1a072581cc41cd607410382024590a5888c70251012804f440b5703ee29ecc17b4861104dd22fb80bf0336a133e40c61954a7a5064f21b111b168cff06830363c4ea286c1065b219c062dc15805ed432a918f61fc2196d0baa4869217180b420b0f13c422c593c7c2ebd19548c5f193d09174655228b80a3027fa0bb0916702b722f9c17cc6c5e4f1891670308856e82ec22f69155e0c1e0add275a13ba09dd44f068b571f35277613b9a29ac0a620a6705ab81dc41d5607a45136a16300fb48a9b449f0b571e4f0b570fbd0b570f8105d853ae82f690c741b17430c818b91afe86c0467f81a044ea28d7a13b2244c0ed0c313c187ea24544bf82d5c0be48a9b0fb50bdb13aca277c22cc2d5c7dd417614ea28cff06bf818b90c321b1742fc04d985d7a32a90d700d8f05e3a32d90c42914219568cea4e8d0e0a481807068655a9ca809148dca4373236780da406ce038c038e81b7c0706071703938104e8a8646770169116968b1e442b015844e5c85c017550c4f022ca117111342c6e091884790413a1b391b3e8d9e0368036ec1b940e0a036e02459150c84a0052b261685ab87dc82ec232ad4c5a263b132489b894dd626fb137ea32dc0c880ca7465322f9c17b4a1ba030102a1919dc27040413a11e4fb34367d1b4c9f8903680369c1c76071a27d125f453779fed839d239e91b3c0daa03670373c81641b380e300e3a0413a2c7808f22d2a0bb08c8b129509ab05ed41ca51cac8e5746cf01b481b540dca037501b50ffb43ffc1f96a69212fa29b054dae873c46d382d380fb88c1b4b9105d847ff82d380fb88c1b0653a19180c0c26cd531b0dce824622459091484a012f7210a44d8424da437b21b481b7c116627b21ca60bb08fff135509ab017b4872943952395d1b3c06d006d5037280e7006d402452209d08f0064c05a70329d0c241f7218d425a9194d05d847ff81ce91cec873c5295036780da00da70ff387f800e520742070f01229104e8bda48b3810b018d40cda45a702f980adc1f720bb08cab47ff832dc4ce8873a473ba1cf11cf48d9e03690369c1b5406ce039481c181bdc0dcf0413a2a19091488570216033a80cec0b4e03ee2947817b48c1f09b9264e02ec232ad1ffe2653048b2122911ac0b4e03ee29975183e0ca7432a233a819140bef0543297b90e0c842c036901c382b74176119568bda4394a36781c140e6b0543231d819d4329a195686e64ff3a1b4819d443ba1ffe0c870653a306c169c1f72091884a249c90baf4655235281b1e0d9a0507a32d917f419ca28ce2ebe104e9f9e4b03258849a5046a048b2373d1b540e7a4c6b0da74b91046a048b237291b9c8d9e06d381ca41bdc936a4c2288170235024591b948dcb4373236780da006d206db839ec1bb40dbe038302a194c2a848c4655a32dc14ac200744a3822b822cc32ad19948b8609d2094a8655a96c44c168cb712cd2321d105c97114bc4a5f445c3260385c721d88413a2ea9216e1b3a4bf68479085b018384b908baa46d3839285cdc209d0d9c86d446cf036a81bd4073a4af90cab528ca332911ac0e7b4fb189168413a482447fc245d1954868e06c78366809208cb6452381720efdc33fc35a432ad09148dca43732373d1b3c06d206d501b380e300e3a0723039ec1c9c0e7a0413a3329170c0baa45cda322c4b948ca646358b1e864582b185a5436981bdc0827426904dc82ec22f6949e687294395239591cae8b8606cf01b400da40daa06e50392c1c8e06ea036a0245943c2122a0bb085e412cd093cd18d40b8612d4887c0653494a8214c0cda49f881d050e848e8646cf01b400da406e807378372c4326252c122d048c4655a32dc43f28cea033a02a190e0c8e0f4369036a80dcc0728048b212885d541b480dec0e564a7f257b0543238290e0c8d9e036901ca52a041b390da88d9e06d5037a81cae936a0918a4e442350128811ac04a012b6a1ca51cae8d9e06d5036ec1b9406d44ad10cab528fa32dc4a7ca5534acd082748950459882ea56486d7085b8653a1ce90e788e7a46cf0369c1b5406ce06e301ba01bdc0dcf0413a122908f01fd310ec84dc83230322c4a92082743672367d1b3c06d006e50371d10fc95010da40dbe127a012291b9c8dcf46d3836a926e41bd81cee936a0bb08bda4635093ed4a5410a6066d24fc40e8287424743236780da006d20374039bc1b961022024527f4c32641ce91cf48d9e06d501b381cde0dcf0413a122908f204780c99250f4a330c1b0653a303d0e748d9e1cb705d84655a332949e68e7b473f217901b3c06d2073594f282ec232ad19d424fb42f2087f90da40dbe022ca93f8091484290413a1b391b3c0e6b039d1ce786e7a93511b5439ea3ee49fe70ff001b480914882746df010a422cc32ad19948e7b439f239f91b3c06d00369037280e7006d1081107dc909149f730c99091646e5237391b9e8d9e06d3836a80e520dee073d0176120ba1f620653a13710c0c2f6a19568cea3fdb239e048b237291b9686e646e7236780da006d206d381b380dd006f80394839ec1b560dda037d01c241b7c0706072703878150c8522028801001175e8fff1249212e812ec0977025e01d200ec80f1e03cc21e681e740bbe301705d84655a313c139c89ca466b14bc84ef09bf82260e978655a2e1819948a5604df8926479fc73343294164058f412310bb08c4f05c30251c48f494bc139523fe1215a92051ef607d407d70921d13d6053107a3211312254920d3a9a8619123d0f4684a5211307a3491ac48e69d52430c81ea548f4044c1295048c4655a2e18128e0cca44e7229584dfc32a948da865a03bc0802c3f743eea3c0a9a070ca50cab44f5814c44864a45f1231091690f42a45c1eaf0cab47b3a91703d4c32ad1e9e87b2452b011309f1412314880244a44a382ea9400e85c6066586b2822f60baf465521ae01b1e0d9a08df0bc78655a252916ec0b8606652336c14ac09bf079fa53804e7432ad186c065246c5a34180d820c56521a0252916ec0b860c1e12ca82462251d13bc90c021f4252a19568b8602e10332914ac3d7a19568fff07ed01fb81f160fa6120d227ac0f628f4e452b0113008b28cca44a52277819ac273a175e8cab47ff819490d888d8b467f834180d7006c103172316d480885d9061b07c8d0fc28f4e466d81140199485c412950cab47ff8888121180ccb086d07b187ff82c3c443c0fda03f703adc1ddc0f8b07d308e840fb8a3d811eaa16200fc2840042ec211a40ca486c4467f833f847c4081645ed2108829b48552104f040042ec2154415be8bea02348205908440827444f042187ff827ac2c821ec6122e85d847ff819490d888d8a46c5a33fc0d020d06067f01a381a7e0d4a06ad81ac40d700d4606b5035bc1afc0d4f024828e9917b60bda4a6d2152047600b2a45bb02529083c232d4557a28ec0ae416fa08008fff055381540104e87e14211030d8102c84c1247f0baf45e3a8d991476136a236f0fff02c506b2c3f0c245d09188baf47ff8231c08d404a2046b0128045e00fda03f703adc1ddc079807c583e980a2006524362236291b1686c6467f81a041a0c0d07067f01a381a7e0d4a06ad81ac40d700d8f0697035180d520d6a06b7835f81a9e06c106ad01241464a8b0f11a582f1d46b22366451d846dd33b8061c42ba0b2a848ba2ebd13fc99de027d2291c18fc0a6f4507a2538129e0bfe05fd1381820023ffc13d604f6029888be40f62850043ee276090984858a066581068a0642f6c0bb08caa4655a3ffc0b1207dc5196a28ec196c8f4e466d822e91b7686de46df236780da006d20394839ec0e12073603a101c3817b48cca431d0536922602abe08008fff028021304102c8f4e42110528c413c3ffc4624a31e03172487420ac0c362819040045d7a3ffc0a6222f9028021f710be204c108b1a2b3d1094205a08008baf47ff82f1d460607dc5182a13d80a620500426121058083415aa18b69eee3d330400456508be44440862e4c2181401186e1e9e420d0a9f87ff827ac0a6207b147a72140112fe181943692245820022ebd458c0510116788b9445848544054581949226c2c9e175e8caa47ff818c00c620cae0329236291b1686810683035181ad40d6f0360827f9164e8b264298816f915ce0aeb0c5d0baf4655218501854065246c5a34180d82226e18ad040045d7a12e809785c9a44dc1d8842c602c680a2022751146089e509ec052e0298819490800891745d7a1b111b148d8b4363233fc0d020d06068381a381a7e06b806c7836681a5c0d46036083568178e8622062b28a71117e04022b550917465528a441d5607da4248230dc13fc8cb6427d219010f0410010ab40acf42b4a20b8ad342f6c3c0a853105d7a17610ca48d8a46c5a1a041a0c0d4603608140112fe05f0062b26c591996137f400f1f7e10ea9f7a8d8b2332d003c245d19548a2e028c1a1b8f9481f6923c0443e161e7622122e8baf42ec236f81c9c2245422ca2ea9130e0452045581718104e86ce436a236781b540dca072b8122917b488de02fd02f1d0d7286ba4340834181a4e0d1f3bb505d845ed830d8447e897f1122a1b480da206f6072b11fd86df037d80e0c045944e522778543417c90a008d7b46838d47848ba32a9445a0c5b46bfa33fc0d1c0d8f06cd0124143e632da18b6a1d809250d7f8ef20caa824621284147c091644df237291b3c1be20c224d6a19568e4e073f043545d547824fbcc23fc245432ad1b9486e64832236780da40cee073d97c8824621c191c1e86d206d501b980e50763e091884a1025214ba85578ada8246287f90da42007425101700122c8dcb46e7a1b401b540736073d1ce78373039b81cee091650d38ca6824627dc93fce06d2048b21289003c14990f0439ed437c1cfa0918873a473ba39e91b3c06d206d501b380dd00e4607270373c122c848a425107f4c9f9417243394245909149fd30ff9a8764085213ca10ae23fe18b6867249ed8d7f82ec232ad1ffe0c77028a07f08432c85e905eb033181fb6a1a610338f778246212291b948d9e037401c601c740498458f02e582d2436780da00e4b072393f28246238291c16870646cf01b400da406ce037401cd80dcc0e77048b21229194c9ff40413a11d8093088d618ed219810ce0802c1f76a068431f03f3908f4048a4fbb06e6853b881a10c7c215b1f9d05b0105f0fce9094229dc42708646122ca1630915048c4655a7f64430485b802dc8837c40ce07b95034218f81f94847a024527d902d2417611ffe217644bd825f80f329008439f2819c0da0078e46ff850a90aa0858920108e7b473f21d011b3c06d206d5037280da20dd7048b212293fa621631033881a10c7c1ee242aa12321ffe206703dd281a11ffe063e07e5a11e809148dca46cf037ec1bfc49563fa8408a175ea06845fb82fec0c7c0c5b4f11835fd0d8086c1467f81a041a0c0d5b035c035e81b16213d45b5016c01f6c87580f77056987ff83adc1f9685b1107287dc82ec232ad1ffe063407ef2819c1ef4a12e42d8082f83f4481a10c7c07e8423d012292712285a0bb08cab47ff883fd0c68066103b003f7942022068448ba1231175e8bf702ff0316d1afe8cff034701a7840ce063e07bd21fa108f4048a46e5236780dd00dfe050b214880a500a4f024c21ed1093204ec4453849085b50802c7df483711ffe1fd9107183adc175e8fff103422fdc17f6063e062da788c1f968d7f436021b050b620cff0340834180fb88d5b035c035e81b1605694f639e6085b5016c0401620be1f6d0fff03f4a16c1066c123119568fff106622dbc0b7007e945d5239390da406e602452819c0f72847a105f0fca82ec282ed12f6097e10620819c3c741241148e4042417a847a105f07968665239ed1b3c72720a207de209149389142f0baf42ec232a91ffe2070075b87f6440ce07ba504c812291b948dce46cf0369c0e520dee104da81a10bf40bf7031e02f6918b68cb646bfa1b0119fe0681069f8351809f4807e1ffe20950fb90fff023d03f2d0c7c81a20800848c4245237291b968d9e036801b380dd00dfb06ff01ca41b562071024c281a140022081440b211a8acac1001175e85d842fd02fdc17f6200105ed2788c159e881642a40108827480827426204218294125590332068836901c181cfc4e7e19568cb727eb08ee023c1fd182881f79850f1f8a85d7a17e817ee0c5b46bfa1b0119fe0681069f8351818fc816a0988209e09f4200b40af2046091905d84655218f80c780cb64665880714050a04d1013048a8246280f4408607b8423c023b8104e883e0235044a4c0cc7f4d08f206ea4413a1b48107c606609188cab436721b451b3c06d207050392c0dd40e7e0665280b40f7085ca04778510c5d54123111dc0529024c2128454341761122c8dca46e7236781b4e072906f702f690c2209ba44bf96208655a3db91f6c847a0245237291b3c0dfe070b038e81cf60cca42e5014a41696850c442d0ac785651f29836901b44b16c417426e432ad0e0c0e4e073f02a1921ae2eaa08008baf45fb82fec3c460acf4417056986dda75bd1b3c072920bb09164fe9848a846b8c7682462126111fe846a06e3a74d0413c4174653c123108520476024c2128022cc17611b948dcf46cf036a80e520e7a3edf05d8436721b511b3c0daa039d0395cfb7c2ebd0d089e3c468502fdca0ec23b8fcfc123108f27e863f3e209e19dc2e6e21b22eaa09188cab448b2122911ae046a024c212b012b40a8645d5219b05c5c2ebd1b1e86c9467f834181afe06ba0ad40c5b858d1029858b95d2873b87dc91836329e09188a56054321284093088ef022b017304af412311cf68e7e43a0236780da40daa06e501b441bae091642452209d11de046a0931073a439e239e91b3c0da706d501b380e520dee06e78209d3b20883e122d0917451d840410a040a4704ff211a0248431f8fbcc12310d9c86d146cf01b481b9406ea048b2122911ac08ef09310400448ba117808c07d723b8019463e7a32aa0c7c0c7a3e470b1a0369101e855d859e823c882782ec239581cee0bda4653a2f9c65343678394c154011ae0ada4216082786239f2485a5a12291c748d9e1b9505d84ec8241740bf019520a922b3e0a1c282a3e769f4d4ee002ebd1954864e45fb818f018b68d7f4360233fc0d020d8f06b51f3f85d7a2f1d0d7086ba467f834180d680d7f036201b2418b68caa4327219b8196c8666164d1f23432b1f2a85d7a18b91afe8cff035c02f1d0a200baf4655217643c12921b4333019491b14868106b50b268f040baf8f8423ae819ec7c960a20194a0a207816186e32da312878120d9232da3e2a8c470f8d02ebd26e685694f161df882ac878e53bec9e92050f1e04820022ebd3c461e3c062da15a90ad28d7f455b033fc102c86b8054d0bc78d0b02ebd19548cf60f3727a693dde8d8f4364a33fc1a0c0d7f036201ae818b69ef005e3a625117be061a050f019390cdc165c3bdf1e57175f1ec73d790400448ba2ebd0a201e0948baa45f030860cff0a48047800ca4868e069f8352818b68d8a4363217f017f40bf703408341c1a5c0d4606ad02b3d105c081642610211c2c408500427d211a0141e8a4709210847041708168200215680c441e23062da2b3d1afe882e067f877891ab6427608008baf4f520788c3c780c5b46bfa1b010d828cff0340834181acc06b806b50362c178e8bdf0567a193910941e4f040b220ac593c32a93d360baf45e3a1ae119fe7a72195486661655051022eb061a36131e2c3d150baf42fe02fdc0ad28d5a468381b183274363d0d928cff0683035581afe06ba0ee38c5b85d7a79fc0ad28d5646ad2788d19fe0d07035c01b183cae2f1e08008baf4f3ba2ae80bf81e230f1e0500c2b541001175e8bc7435c235dd19fe0d0a06ab01a10f1f479380c5c8d7f436021b0519fe068106830356c0d700d7a03560362c3c728baf4f2b02b3d0a92054c054b815c0178e9de245fb864e820022ebd0acc084a040b210580be478ea1674163a19fc8682467f834181afe147c0c5d06c906bb9d9a86ab21ab13c468cff068301ae01b1e06c13b35056a42a613cf867f2789c341415685e3c1001175e8cf6031724dcd246c8d7f467f833f80d70055a05e3a2a689e7c2ebd0c340bdf02b5277b4f11c33fc1a0c0d7f03649e1d86ab21ab119fe0d0606c781b0427ba316e08008c3602a5018b1159e85820425015e11054205a08008caa42ad02b3d105c08164423010900b0c8cde17ff11ad3aa70bc74d65060c835c4770032942ebd19548cb648baa33fc0d700bc74329244f082b4311c339440792248122a178e913d1aad0baf4ef782f1d0d72868106c383218327418682492193a19548d5646ad233fc1a0e0d8f0363032d90cdc193a0c440c473b910400462da35fd19fe0cfe035882059108c2c2a12ac12420bb0891646e52372d0dcc8d9e036801b480d9c072906d5838180e0c082745ed22a1922b010863b6a32da175e856a4a02856985e3a188465b41448143c1e020d888d8b467f834180d700d8f03609d9b82ec232ad185c061809e50baf46c7a1b2519fe0d0606bf81ae8888412310bb08c4f05cb8256c30aa09be308105d84655a18c818ce16660bb08bda44c5915585e3a188462dc1b801bd4103408dd0c5b45d7a32a9188e56960be2130a0da206e602452245908ec413e3af832da20ba26ea2064245a19568cb705c313c784ab849885af832385a5412310940686208b888ba4a5d81130805432ad2ca010da3a7d0d9e06dd962d8ea60cca861b862e824624e9d091484a10b16a32ad1b7e90eb46d3819b0895c1b380dd0402a0bb08dbb46df236780da406ce039481bd809b889ba44c38261817b484d2104f16d1436901b440dec04dc44dd22678bd8c26e923fc22ea16b605a91e17054405450acf889f0d7f8d650c5b85d7a32a918be0650467b121a867b121b8246228f82da286d20368860591b7686de46cf01b400dd00721024c22e2c8edc604c150c941a4707222ac1b4e68661c96901437290e474e9921b406cfc462c242439191c8e8d9e0368036ec0dd25906205293c00e6a01b480da206f60246232ad39ca1d11066522958150c9d1643932393d0da00da70703036fc0a4289461175048c45d72175909480b9739cd0cab4e8004fe037280bae433606c71170c0a864374236780db20dbb022e222e913be14a508a3048c42e082eb91c968e4f46cf0369c0dd00dbf022e222e908ac464a0bb08c4f053b819f02010873e4b2821b4012f604be02f401bf00e684f3a18ec329a396e126239bc93f80dca06059175c8dbb481f9b1c8655a332914ac0a86451f043ac27f0605a0ac82b6e0da406f627f10e7b43a0236781b540dbb07258375c80dc2ebd0d888d8b467f834180d7006c103172316d186c51f611ce283e08008a3b03292327d18340c16063f813e82c4089fe420c04c28374214851b3c1c0a39602ebe18f6327e175e8652460b018245e3c65c076341001119e0b274243227fd105c130a122e8caa4537a727c196c85240293013e8c2745881193e850209f50dea27f10caa4d5706fa90cac0ccb051d819490d888d8a46c5a363919fe068106830342819fc068e035301ae01a8c06a906b50353c0d820d1b0d0f871f9186e05880c5d09174246271701dfe8e9a07af2462c37348a6f48bf814880f5c8f3f444d822e91b768dbf46cf0369c0dd00e7b070704020150c8a3e024c243ad12960b5e0248229391ebe88ca0473848485d7a17613832862205e3a2f6c0c3412ca45bb070f1389a8546054783e7922164f2a122e9c4507570462c16f408cf02482677824246b350da406d10e1f822e9380a60da09188cab46279c328246232ad189e0f0703bf03c29359a86d20368860d91b7686de46dfa36780da00da7037401c401cf60e06071381cc81c1c0e4f02b88402019948bab452b02e5c150c84984dff828f8187c15fa175e85d846552316d18ae8589030c819980c340bc742fd06ff4380e0f0703bf01e111dfc9bf71e15118b0e021b9a844d8f1782002233c0a008b2a420b0a9f844d82268290c17610e920ea70755a3ab91d2e9acd444d81b4811748e5606dda1b7917b48d9e0368015440e200e27221b0caa4655a61f82cba1b6e4dc706c5837be0cca48baa336c9254245d19549b9b42c4045d519fe0cfe0347034981b1e0d9a0329232d91b148d8b46c721a041a0c0d0a06b5035bc1afc0d4f03608346c18ae86190dd006eb90e920ea7048d03a391d5c99dc0d66a17040da406d10c1b236ed0dbc8d9e036801c401c4e057102be2152089d4245d175e9b1448c5818710be01b200537a28e8092085c90339261c118f613ea1d8c997042991a1f86830347c8c5c60c8dbbc10012458890b4c18a11989ebc1b403a14392d1c9e8d9e06d381ba01b7e590609188e7b473f21d011b3c06d206d5036ec0da20dd7022e222e908ac0498444d06dc10b101b77467f835fc18b6862e49c99aca86552363c0ca48cb646c5a311c1a0c61061e540f9e2c830eff474d01da036ce8cfb36cb055005bf057c8da91b6587258bae8655232ad0ca486c446c5a33fc1a0c0d8f0360832d919b60c4706652316d1cf6858806cf03d7923283cfe19549b3e4727a369c1b7e08ba432921b111b168cff06830363c0d820cb646238316d0b100f5e444d8f3f828e0a6f848ba32a90ca486c446c5a33fc1a0c068e06c7836681a9e06c108c5832d9188e1b20062da29bd0b120588051d01eb91ebc849042e081724175c867245af031e87afc245d14b4052402931a678246232ad170c066c0c0984988290185a8d868caa82cb063a865523c1c0efc0eff4d5c81e11361086524362233fc1b1e0c47196d0caa4655a45d519fe0d8f032926bad196c8d8b466d834180d820c57430c830d81dfc8f0a444d822e91b7686de46cf01b400e200e7b0713815c4199485c10afd0baf42ec232a9195686b806c782f1d196c85fa08d6846dd19b60c5b430c816201e149acd436901b441cac183645ed236ed0dbc855106cf01b400e200e7b071391f086df05b45113422ea175e8caa4d5f832d91b1e86c9467f834180d8806ba0ad4065185d7a32a90c42066e05e3a67c0328c32a90ca486c446c5a33fc1a0c0d8f0360832d9188e463216ee19a209a81a9c475383b781e0e9a3d451d819490d888d8a46c5a33fc0d020d0608c4034fc1a8c0d4f34d904004d44a101808020807074726a3c9b0c32a90d3c0d8f065b218901496275e0ca48d8b4363234181a0e06c134490baf4655269590cac0a3b032921b111b148d8b467f81a041a0c068e069f81ae01b1e0d4606a781b0421309a1f0d36031280b120588062ba1868178e85fa34c9091748c5829bd148c0a4a027d01241119427fa0bb0877e03c223bf91e14889b045d236ed1b7c8d9e036901ca43032898717b50c4a0d15a2ebd195485d9032921b111b168cff0683034bc0d3c0d8f06cd01b04196c8c5b4525847ec232c983949c38160413348c7b0ce50caa48c4019491894118b03622362d19fe0d0606c78353c196c8a4b08fd829bd232c8a3a045392388329236291b1686810683035f80d82618a231c0d0f0869068606bf8463821a41001122e845e045f89fe8329259144ff436fc22e412882ba222ea0a2067be08008baf42a202a28100c080b07cd214400ca486c646838343c1ab408670ad10d8b4683034a81a9e67a2137484dc441d900b89cd0caa82ec2136509b88bea0cfb219202246985143690e8a82ec2313c17b48c264394a367872fc44d435c42ebd19548614061503ee919ec060c23c30917465523ffc145e091b0247012c8a474245d1954851809f50917425311bc87ff82ba82df41001175e98df4cd3215101d4c076e03ea0201810160bb702ef04d6433940a261ed70e4f0bad0caa4cd4819490d888d8a46c5a1b1919fe068106830341c1a5e0d8f06bf0353c0d820d0f026a01331148c12aa4808032d90c481054421a2611062bc60d90dbc912f43680170811345e4213d604f60c7d065285d7a19490d888d8a46c5a1b191b1c8cff0340834181a0e0d0a067f01a381a5e0d37069f81ac41acc06b806c7836681a8c0d6a06bd035f81a9e06c106878346c33008eba03bc02ee8270a918b04f5813d8c7d465a432d81970027d065e8312665e213d604f631d704004cb8863ad2c8e8466098ea109040b4641cc8b41001122e845e045f04848299063f809f413fa175e991a0ca22176417f4098f05ff0265832b20c57462da65710a6461e626d490104280965e8200229ac0a6219514200813f9140c18f212170400440b26528122e922c4485a11908efc10011056082e02422239c0b1c2c9e175e8bc74c9f227ac09ec0a6b31f504004655213503250118b0c7d2132425448a46098ea20b8105605f242422186813760504065b246610c48105442c0867282002245d1954888604438201c09989198052304d85196c9010451d8120828041001122e845e045f96478200264450848084e0a0784d68c86a33fc0d3213c220250400467f034bc102c899b4218934b820022ebd0bfc117c026401945102c86c64218945d82002245d08bc08bf13f7040043622363919fe0d0a06978346c31c6133208008917440b210d1110c044402c48b0a820021b111b1c8cff0685034bc1a360997421202138485c1a041b14194a080089174c6aa22fc0ef0165e051301da930c2189420b30400448ba623d101e0eba02008201c123418934c4806244312818c7451d987d8655232d918f618614292019450d888d8a46c5a1b191b1c8cff0340834181a0e0d0a06a5035980d700d9a06a30353c0d820d0f068d8283d11ce058e0c54214c809021402175e989c4c4a829bd09f804864c4fa30d817be47d2247e862e4567043485d7a2f1d0c42121943392160018b6853130f3117b1b1f0a260e9d10b70dd104f6135511601a6d180f448ba46202316187d427e028e80ca4849043622363919fe0d0a069f8346c09f484700909117b1a7f065246c521a041a8c08cf0a010cab473d83a1cc0745269172c4942203c91de302d0dbf302d0400448ba32a919be0cde0537a28e80920964742330205911be090b442309568c2f0c578292031ec20745d5626d4316e08008baf425e180f85c30cda848ba1a381a94147f09210cab4383039f82ffe2a1a0dfc0700307b0a3a092109fb446504908246238291c1e8d9e06d501ba00e504d622218382a0b14187219548cce243706c118b709e6427823028313427d82854336c66541261129612421954869e06c79602822e222e911564d8a1b1e922d18b709174362248b119fe08ca289b05d8437421ba50dd48d9e036801b481bd406fc06ff81bf81cac04d944fb0261c09c0050a45ed2301c278c17610dec0e5626e5045c4a5d822ac413c14a808ac0a864a73045c8467964786778cca863d0cb683408d178bf185fa0300a17ec4587827ccbe84123113d409eb03c623c592ffc5d12147e332a0dd086ea46cf01b480dc00dca06f501b442cbc17f30b9d048a82d803cad2afc97420b3a03c6d2da8209e2820163c4b6925cccba5c12312fae86d1436901ba8ba241231092217cf453d840211cf68e7e46cf01b481b9406d10beaa10f010de209e2e4c04884b8b0209d29ac3c5a2e4858f228205f361afe18ba2f8e078c44f5810f8b1e439f8273a434a2f4c043e0bd805da409148dca46e5a1b991b3c06d0036901b380df40dbe078b228f808980459454322778115609ca44c3082782d803cad2e541726024421b990da407060bc78a868bd1848c846f05c58087c5e720d9c86d146cf01b481c1410d242520a868bc7216c0121c0f2b4b9503c59147c044c0543250691c1685d129490dda12950a3e1e2d17690bc5a2c3cb90c5e090a5c0f16451f02a19149e0f1b4505245ec6a5412311956965e0bb182a19094204a40290028f8122c8dca4373236780da40dc6037c037dc1cf60e4e04df033292ea00baa46758565047fc38290e0c8d9e036901b380dcc5c6e19548522052783c6d2eaa8a0a467f8352d1afe06c403408316d0ca286c823410caa46a50363c14168c7b196d048c4655a12900a4013b71755048c428805ce809148dca46cf01ba00930894b2afd0caa463f855ad0d888cff06a50363c2914282e091888de0ae0812610dd08d9e06e5168982d802e980a205cbe0da41baa2afc965e04a585bcd2e2c5c9e0a440a4f0ad68f1b8b2f16df846381440b23c5c392e2a161d0b8f85b2cb8bc12310922144c09d301229122c971602350827828816ce823c16bc82d305c482d965ada091884910a2604e98b7f41231195696d2424885be90b4c144c0b7f237290dcc8d9e0369039ec0e0c10d2480416ee82452245908d41692104f16510288059782dea96bd2de716eb0b6f85a1d0e0c86d20b23a1b9882041290170c43b214ac2a1a195685b00a4d0209d08d409164a5d2372920c88b8606cf017289f2c5a1d1c14870646cf01b480d9c0dc6037b0209d11fe8f1642670261826cc5b2cb5fc12311b7c06ea279b1109436901b98b44c123120108e7b43a0236781b540dca06eb812611296157e42d315c88b5285ad8abf411e4b5cc3c6d08f20a1e0795a237808f056fa0bb085a60884a1b480da206e6038703958091489164b490209d107e0b570793a2b7d29b44dc20918894b024c21ba10dd286ea46cf01b400da40dca0705038681c960dc7036885a2d0b4c048a4b48a11e4ae34209d16ae0b4f0793a3cad08f452e20a20165e2d0f0916446396478655247800ca48c5b43622362919fe068106a50363c1a8c0cb6427f219c40cdc051c050582a19149e3c6e102e166745b3811b809108652446f011e00d888f1b467f8291c1a94282a09149022046f011e41e368f2b4523855ad2268282a2c4096450ca50caa42ac82b3d1aac86ac467f834181b1e06c1065b2311c62dc40211cf68e7e43a0236780da40daa06dd81b441bae59060ca489ff46c521a046a34215c0852279e0918845c445d222ac08ac4e860f1895e64587858a520108e7b473f236780da40dbb06e501b442c3a048a448b2117111748429041d08278b0f229282c3a15cf467f81a88274e88c7028809ff8288028ec27f4586d16d405891e4f09174655258042c120490424c844250da406e6048b2231c2c180cb64aeaa582c34f4363d19fe06a22ba90caa468f21a410d020d0a069f036582baa32da195486562bfd0b760cd109174288028ec09fc86a246a3233fc0d02068e06a5036181b14049043292327909321109436901b98091488de0af3a291850542d3c6434245d195495cd0832a35fd0d808cff034081a380d3c0d8f06a3012412baa0cb6428f0144027f41890851c1440147427ee113622ea1b7e936c175d069e0453900e85250229c189404e948c80c5b8245223bc169e3cae0b600b6a05b382e98acec23bc11dc0f2b478da55ad18fe1134141d048c4655a12b014ae048a46e521b991b3c06d2073d8393819948b7f1755156b463f8510836242ebd2b2427fe17ee2f1e17d42f6a09841402196c905628fb06d1037b0209d09b884d02b19099e09b90678067d829dc14f60a7f02a0819f00ba055a60844209e099c13c6133e2f6a0be0130a091888de04ab8283d098c279e175e860c060b01f781f740f2707cd03ed91edc8bc74288031fc0d709135193f0400448ba2ebd097404bc03b203c780a20065243622362919fe06810347035180920846813ff06c448b60d8b850f031fc328c12311956953a0aa9a557019948e7b46cf036ec1b94045c445d2255ca534176119568616030c01ea129768896036f242704e7417612a8a85ea05eb0309c1d760faa07e723eed2a3c860c0229011582a4c3d9a09188cab4665239ed1b3c0dbb03700372808b889570237048882ec232ad17ae05ec033001d801dee0f9607d783f7c17960bcf03f423ef90c1815170a8f2114808ac07b44625015640b1209eb09db2316d0a92139c0d83045c46dda36780d9c0dde0413a11d84af454543d5415c42bf4245d189e14bb444b036ed0dbc8dbe46cf01b400da40dde037c01be80dec073006130539108ac095e447703de9143c0c7f0328a1b111b148cff034081a381a8c0490451d011a00a00897f13750c76219f048c4884a1b480dcc048a44ad012b00bac8a864394236a8707c38391b4e36fe137e098613950cd61995057a08430619259505d8456fa536817cc2f6a12b4175a0bb08ada43010adf85a78fb68246239ed0e808d9e06d5037280dd80dd7024c2113808d4094a42e90916824621b390da28d9e0369037281c9606ea048b2510c5d74236c4a542729139c8bee0c3d089611750916489210d285b502459091485d6441f823fd0b422b6a195686e84374a36780da00e0a072581c10150c85d64677052c841d0488841d84d988fb894a824621b390da28d9e0369036ec0dd408ba422604988246232ad0da292504369017280dd40e7e086924e7424c4100110cc5156122e8caa4517033d8537c149065b438690e1c8e1e46cf01b481b4e0729073d839380e7850ba08e00a4714150622178f06c927bb079443090176112f4097b03ca226dd0b680dea437b237b91b3c06d206d3839ec1c9c10d2439e144185d7a2fd8266433f90d048684467f834181a140d7f0364835dc27ba4442226e135a0bb086d44a20236a8183e0c1b072b8bda82180816891a0acf8423881682002205908688cfe467f868683470490824621b390da28d9e0369037280dd410d2448b2128824c444cc505c4ecc2eb41b390da2925046cf01b480e740e7e09d990d284f7827c879fc100108e40470040b2427d19fc84b1067f927e82ec216d0175c85d649d9a306c183e2f6a12168486423893d2848ba1ae10d748cff0683034581a3e504e1aee2f1e119c054c27ab0a864705238391b3c0da709d2036fc45d4124123160471121704f81e2d0d3649e9890b827c07a482df0b2a8200215a90ad2940242a60157081ec2f7c0bf82f1e0a98205a175e856a42b4a2a5c156e2f1e175e8c1703050bc78693095682b88afe82ec225e812f61366170c4fca245a1a3a0894252a17362eaa195686ce4368a36780da40741073f12ab82e002e78163c2d1a11be242e0da439fa1cf6332a16d605b40f09139d12950dc606ff023ec284c2a5840b432a90cf2423619fe366a171e255a09b88d9e1bd508df102d046402b5245942434341c68d42398119c427e099c13c2156c205a0c4c13c60930845608b90c2609b908ba48f68afa8465848485cd8bab844d0afa8814a2b690da41c3a0862085e25450e0a47072383d1b3c0da706d501ba01b7e0728203705ca1995058902ac84eb862dc32ad0ca88ca74335019d0665435fd19fe0d5b0358815c0585434181b161946122c912420530daa1caf048c436701ba0104e844a09310a8642948cca85c30cca868301ab0567c17c90d788d7a467f81a041b1e06c022f50c3621f5048c423081188091289f3037321b481b7c22ea0a2843221b948d9e1bfd040048fe09d785d7a32a90c280c2a18af0b0e42c40570836901bd81cac4dee0da41b6222aa2f6a0800890b4243248088ccc36391a14346e19fe355a222618ba1374915503088bda82d902a9c56d441043624369c727c1708897c162030e439ed1cfc8d9e0369036ec0da208ba444b882782002245d269c8a5e09aca2218110e48ca183c2f6a2310462e0bac8b960931048c4655a14a00a52049846652375d1b541d0208008baf495f02ebd19549324099884cdc263a8c2a06158176817740c574986235fd0d828cff068301a301216848642321302820021004100e127b096ba31188f0c1001122e8baf465521850263a8886044381004100e127b096ba31188ed41001175e854404030202c176e05de2555040048bc0242d090c930b4232049ec26188c4608be02059109c084b093f233fc0d3c11f613ad12fb25450400448ba4620092088df08baa33fc19fc1244102d0917434701a780d7004904846029288d241001175e8caa44050202c25d086140615032bc18ae8d7f4360a33fc1a0c0d8603460362c121692020ca3040045d7a2f1d22f006b8435ca242d19fe068104270239808e4084b0362034f81b0e100d2403040045d7a4b050a8812cf420022ebd101c4a9a08008baf4951225d812ee4aee1954865243622362919fe068106c781b300cd032da08008baf4955225d812ee0748095c21949119648b2122e865243622363919fe0d0a034701a781a3604904485a2928095013a619b4332a08008baf4951a203c1d740bc748bd86b889500100122f8205a08008baf454581f50122e8caa432921b111b148d8b46c7248b119fe06810683034280d1c0d37034f0363c1ad40d4f068d8242d119604904525012a014de9280065b2189084dc32a9199e16461a2c4602080090b1102d0baf42ed02ed8176e05dc0913045e022f8090b42432499524a686524362236291b168cff0340834181b1e06cc06a7918782002245d102c88860443846601954865243622362d19fe0d0606c781b04196c861a24a909f6142d0c4a18af040044038237c91c41b390da28d9e03690392c1cfc417a235c32da19548cb6464321b210d02361e0ca48d8e46850346c08cc121a0ca485f246c521a046bd43ffc1d568b1a1d6f091748c4049082b5244483174355d0d02357e1894465a195486240846242e465b433fc6bfc1b111b1c8cff068501a381a36487a08008917422f022f88e1433fc0d1c462e2310117808c5848685d7a2f7c0ca4913c0c5d065145ffa1b1119fe1afa21a486d203688209d112e08ba46dda36fd1b3c0da7073d8393c8684367d0da0371e1b3c06d003880389c89dc1b44413c11c890043218328c2398643433fc68b442f46df445385ed4109827541949137686c4467f8d3783680dda869b89bb86cf0dbb87ff835a81ade05be0b250cca42e0815c42be4436036f4123113e4089b045d236ed0dbc8d9e036801ba01bb411dc09310c57489e065282380490836906d183408d5782e1094a85cb8bab832921b1119fe069e04eb226380d888d8a467f81a040d3c0d3f06970351813ae8a5a0523013e8098413fa1dec065248bfa1b1119fe33fa22f0242a2310117808c5890b865b218f0339412a4537c232c102c88df09210bf70ca30baf4655246b418ae8bf7031081945196c86c4467f8d8f8655235fd0d828cff06830363c1b160cb6431e0651825409d7840b211c408c812420cdc32da0d021b221216848644658124111be08ce102d0a4b03120275d22f61a7a11360dbb1175089a09310c7a0ce50d7f467f869e8625118c820c881682c48c5b848ba12c40960124222f61a3a122e8caa424e024e814de8a4b08768cb68465848682002217c0864205a19fc8cff22eb0c5743120cb6868da34281b1c194a0d88194a1a0c1aea14de868c46830d4f85432455522a209860a430cff068301ae01b1e06c1214505d842fb115e868d2341c6ad42d5c0ad48d5a468381b1832942fbc66d4136509e084e0137d0cff067f081684c50521861d026282734176113748c0609b30d061b170cab42e08335c57fc40e026cc15642b4c176122860bda44cf8136509b889860300026f8278c1761155604c4057da2f984dd42f1d19fe1ae2221c362e0ae22bea119e2caa0f008c7f1e170d071a6d11321b150cff0d8906c4467f8d4a83408d6a846d0421861d8cda86dfa43ad1b4e05c107278bae8214848a836901ba824c4255c22d412291b7c86d20dcd05d8430081800677c10a022e432ad0dd08dd746cf036a81c140e4b03a002a19175c85d642e090d782b4a1b051a0c1ab2178e8c360c5d0d060d83057115f7103f09310f9e444d8f478246232ad0dd407060727039f821a4849842eb212b8172e0a8643360cca83d42226c7e34113011343d2a091890df045d236ed1b7e8d9e06d381ba01c9e43520da40706150d061a0cd110da150d048c4655a36ed1b7e8d9e06d381ba01cf60e4f024c23329172e175a109e42ee19fe0d37034f109b83690dbe852b0cca86770a8683680e2786770cca8369070685cb8cca824c2256c2eb439381cfc1008175d05d8472b039dc17b48ca64300865484ad849882ec225e81d2c076603c883cbc0efc89f3021f040a509b286d20ded0436043b082782a50578835d23418364c3678725c392d209c8d9e0437810f084cc2ebd19548cfe4854908985d7a32a90d1c907e467f818501854404e0bb08be605f58654852584ea882a109884778295c4af41001200a245e15cc15c20da01bea1376275e0da01c9a0d9c209e175e8caa4849230a821189056196d0baf4655218b118b68614033d0cb685d7a32a9185441ba175e8caa467f21a090d088cff0683034281afe06c906bb907385d7a32a90d1c8d1f4348233fc1a0c0d0a06bf81ae81b2c1054065b219e820ac0c5b46230bc7848ba3ffc1f161242091884b4025b0498848ba41686554312862dc37290dcc8d9e0369039ec1c9c10080bad05d84308018385ed419642484245d1954891e196d067a030d062e833c8189062dc1229122c8479046b882782ec2392d1c9c8d9e036901b380e5206e6037b02f69122c860e081c04dc867f86b68463848886cf06e885e3a20591aee8d0a0d090cff0362065182ec21348180c0827441f09ba861b0aee82510bae860f04dc86cf01b480d9c06e60413a11e4245430d85e3c39f82010407a0dcc06f6081122459107c13660da206e60413a11e0245436f80dd40e4e045d21171091885d645d72256c128e12621b3c1b3a1afe18b20a220c1a09ad0a3b050d8a6f84f584e985258189027641340413c12611154209e200832ae08b289db13951002102d067c067d8cca8341234181a3e1242

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21858 25953 == pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21858 25953 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 7 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 7 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b58 : f 58 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 53, 65, 79, 85, 90, 113, 116, 121, 131, 145, 169, 180, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 58 ||| neg 60 ||| neg 65 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 116/2=58 by decide, show 116%2=0 by decide] at ek; simp [b58] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b58 : CertH5.Sinz.extAssign p w 58 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (58 : Nat) = CertH5.slot 57 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (57, true, false) (by decide)).mp ⟨i, (coord (q i) 57 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b26 b32 b39 b42 b45 b56 b58 b60 b65 b72 b84 b90 b96 b103
