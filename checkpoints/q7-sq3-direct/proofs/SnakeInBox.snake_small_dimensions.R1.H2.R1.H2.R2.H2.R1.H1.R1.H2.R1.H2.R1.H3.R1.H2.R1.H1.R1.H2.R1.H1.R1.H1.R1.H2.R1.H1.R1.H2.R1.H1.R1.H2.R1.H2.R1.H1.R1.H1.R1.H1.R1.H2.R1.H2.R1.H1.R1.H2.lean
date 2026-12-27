import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 97316511015053))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 26940786663433) (leaf 31338833174537)) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65425170161703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221912093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289)))) (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 44535120453701) (leaf 44535120453641)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 44535120437257)) (.fork (leaf 48933166948361) (.fork (leaf 48933703852041) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 130306960629957) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 64327672045651) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470319253)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (leaf 52232641470487) (.fork (leaf 65427317907527) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 142057860602721072089546950))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026649)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 149916247450678124873384112)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 66528306045013)) (.fork (leaf 68727329300565) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 152334099125940578825207992)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4505991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4506021) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4473303) (.fork (leaf 4473305) (leaf 4424157)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4440565) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))))) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 38924746820)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 5046837) (leaf 5128809))))) (.fork (.fork (.fork (leaf 5210739) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 5456529) (leaf 5538459)))) (.fork (.fork (leaf 5620389) (.fork (leaf 46847615557) (leaf 47653020231))) (.fork (leaf 48458424905) (.fork (leaf 49263829579) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x282c216140800cf53282c350c10818093b024f024f8127e0e3a038f039e80e7c076403b283b6c0edc077003b883b9d1dd40eeb076b310801d74d43304db93d4ca0b08c96286dc65a851b04365246225de0800cf5329f7a2938149e052903950395c1d2c074c03b401eb81ebe0f8607c381f181f1c07c947cb03e5c1efe8efb682c21870192c50db027a14ff5157648b1455f02afc0b4c0937049d0b95962ca86654333226dc68da0c9f0328835580cc00d2b030f34ffca5761f06161e425e1e755058464b02a1d0d10868a468b2327c194c0654033281ab81a740d5a086cc5168477a18899ea65058464b14da5120e04fa04fb013f01c9c0728074781d240ecc07b407b581ed80f7087ba07bb023dc0c4c0f6643be213d008e209b72858a28d8a702538f69d42cbc508620c9e4329232a9193e0ca60655819680cec06880347035581a3406a0030f230f9a760852e02e481718150e879c4262027bc08780a9a42a4a29b8a3523d9ea0b0d0db02dc230780c1c07a647b3a13da08541001a0b08c960d6694e64a73e097b4dd586a50d4ad4161192c06744a44a32ac1a2e4ceaa0b08c960946a34591a2e86540655835680ce819fa187d50db03d8a2b1841f2304403c4af361194c0cb7067781a907028887a42189a1ba7a994161192c50db055d82af8157e4751507c8dfdd0f628c9e5344010c4193e0789432d019d81a9c0d56043d030f9098c85c6180f4f5329a683f781fbe0e6e073783ab81d5e077403dc83f281f960fd607eb81f69a5385357428cd190a8d4243659ea65058464b1436c82780fbf47a3227be085c1889a0b08c96286d941f4a65485b405dd81778177e062a039a039ac0ea80eab03b903db80fd805ae03121133c0fa489b7056303c1909e8532d464f832780cca4751086cc539a7a994161192d13d20c44d2fb42fd018a40e70073a03ac01d680eec0f7707ed02d780b645058464b14bf42760948906ab2355d1ab48c9f032881950193c066503430345821b2517a03ea226dc9ea65058686d81e1565e20ac6107c91d44151eb044053321e4109b06a52a0b084f40f0b08ef431133d4ca0b0d2b7458b8163016340731073301d441d4c0ede07b503f181f9c08fe07d7211c4a5cc84f40f0309b7282c23258a1b607816968945e816ac87d0469ba34e9158c0c9f0653083e4193c069e067301ab065e23044a0ff5058464b1436c146c3d6d674b02af8157e355d453f91d45193c86505a368327c0ca20d560330034ac0c3cd2b907dd2307c88d615e6161e425e1e7f529f282c34a8d1c9e07482958213d077d546a1146c10d94332a3339193e0ca6066d819c40d100652069f940a477d54a650e72075928845177823c212181ced4a66a0b0893a04f551a8a82c211c4a5228519027a01c801c7e0e7fa2ef51a84515028d8a5148e3b071f039ee88450988a50c8452071bd108a7a994a080e5c0e9ea21104004477b4860a210886a0435839a8136e521b42ba038fd5e9e0c46686d948d00e48d25d4563082e05308475e1069883e4630e0c66682c21870192c50db109288489532631a3099c21c990a2046cc1c8d50db02b10d1b4827e20f90965041d0a0b08c9603922118008e888c7292501c99183e51d1430f31ec426e411e116b4d1cf446d035ad1adc86b8435d21ad81ade06b906bb01b000dd406d106cb81b8008a2bf2e0487a1495087d47aaa43c0401686d8158868da413f107c84b2820e8072442300281808e8d22403932e0e290054161192c50db027211b30a438391aa1b60ac65dcb34667e350e5f45878bd3e87b4100111de88a7022a03aa8136e50db284c81005a1b63dae28f7b47c5a3a2074642b10d1b441f251fa209f81d1108c00a06023a211b8105684a8043f026fd09d4546a08f08d6b435c2e0e10d6c06b9028281b001b2ec842a1b6410a0ea10562286d883e425941074a3d1356645cdb38c86233436ca354857403a22118068da413f023a347440e8cd1cf46b5a35b90d7086b606b781ae40dd406d106cb8fcb8a3861496a0b08c96a109040146233436c08dc082b68e0a1ad80d9406d00cf9afcb82670b23b450f34138200a2d69a1b606c0037d037fc0e12045159e9220f8107e043e06cba1ae40df0056628d6a18240b9813e9331905a404e3b09e057341d41161f43daa15a519c4433838dc1c9e07320735039b99ea65058464b026de3795465d1c7c0ece076f945dc3ba53d4ca3180e6f075781ee41f9607da67a994161192c50db8d770c46683e9461d0c620736a2ef5058464b145eda2f40471288e2158809ac04d804d791d088ad945a20e4145e2a0b08c968c390efa0200a2d6908e25168425081288128c0947073f03b981ddc05bc05bf141617e003aee16b48c46688a145410c5c0b7605bd945716b465058430e1436e43353d4ca0b0861c064b1436ca1de8faa4523016148c58440a455dc62885ad23119a0b0d13642f081788178c35a528a283e990b0b0b46152c0f07682c3436c09e8511c4563026bc09b01c8503cc23c79089813c642912630a82c23258a1b6511f2895944bd148d42ba9ea65058464b0161636153d4ca0b08c96027a144940b0b1bcaa0b08c96286d81358148c4168a23d09b7a2315058427a14161192c0585231745e0a82c21870192c0585a22507562888874082b04dada82c213d09ea65058464b026dc0b0a461c237a4743849b812700a320a36086ca1995199c8c9f06530336c0ce206880329034fca1f0d0290e8150f168148f07a86d8fbb87eac35b308b740f5a875b40a43c354161192c50db21018faaa8148df981d7650e2282c23258a1b6058521430efea82c22a580b0a5058464b1436c158d312608028b5a67a994161192c05260295029580a580b87072b03a5c1d9e0f5e03e203e3c0f9007ca43e603e680f80d0b7428c8f3690cca8cce43342327c194c0cab06ab034fc0d62058520ab90aa43e1426dca0b0861c064b016148c39222e9ea65058464b4740a12e0efe8200223bd9ea604520453811500e380e7b03a403a5c0ea40eaa075721d641d3c8e7f44db942007c220e9b42b10fca4530820f9284881d41161e425e0e89074463af0834c13de5058430e03258424a31a314c9856190e8c8508060f81879139e99e31aad0585a0b10f1a426c337d862322c580c64073203a901db81dbe07b407c383f1c0fc80fcf03f4141850a320a36086ca1995199c8c9f0653019c40d100652069f941610b0a3d190f0509b7282c21614a0b0861c064b118700fa285628ef14f5328262219c1c6e0e3b072781cc81cd40e6e439c81cb979d639de9ea6502607ef03f7c1cde0eae075783b9c0ee807b803dc81f240f940fca07e583f581fae07da43f8213e40b12430f428c828d821b2866546672327c194c0cdb033881a200ca40d3f2813af4650b513d629ea6469a9ea64ff607bd01f710fe407ea03f481fc41d6e0fdb03f703e6c1ef607ce03ae01de00e780eef0787226dca0028937024e01464146c10d966a1a1995199c85a8064f8329819b606710344019481a7f3d6223304ffc07d5b0ecd0b0511ea158c3f291ec981f859ea605828d41040145ad33d4c0c9c4f6f27eba24ec094204a204a30251c1c7c0e7b073f01d981d9c0768076f01dc81dcc07760777016f016fc0ed7427c81624136e3d71075daf535f7942d69188ccf531d6ea24dc09380519051b13f109f6085c205fd02fec18be0e76075b03edd09f20589476b0bbb075501dc40f6c0f8e07e303f6859c690d9455d81995199c8c9f06530336c0ce206880329034fc9eb03c1e08f08c4667d5227e813f607b085ef4f9e27d013d4c9f464f9a473583e3dcdad3d4c0e500f5e735d07490755cf9aa7a9811480e380e9772f34f5327c7214981d3407c05e6d2162409f209b706672329879cc1dfa9eec84f927be93d4c136e3368470321ad80d8c4f7f27c08f59472b93dea0b0442d67aa904015a090478a7a9816000b120f7f076b03eb81f6d350e09f24f5303a00cda11dfe8589039010fc858b01d480edc0edf03da03e1c1f8e0fcf216aae0fc0a320a36086ca1995199c8c9f06530336c0ce206880329034fc0f04840059788f36012f6b47e097d0ace058393cc1192c051a051b814708752446224cf90eb09e7c8e7b073f03b380ed00ede076f81dc81dcc4d9f0ee94f3c61820fd6a79c03f781d5c07c99e6b447921829118e79953cc81f943e140f093add2183c3068477a18899d868907027d027d809f80e4e039403a3c0e92076403b301eb81ebc07b407b581ed80f7087ba07bb023dc08fc0626062793b11136e4edb03be213d09e208ac69e1f4f0603d8a16448680440a452d816a5146c40c061f2cefe854b11c989dfc8c9e464f819680cec0d469ddd32f127782327c0d3c33af468b2345d0ca80cab06ad019d0187c897b43009bab833881a226714327919549acd464f832ac08620cdb0338835580d40087a061f218790c0205b845e701750098c174312ef0abb03be213d0157c0abf1bfbb18290f628431064f283e4193e2688032d019d81a8c0d5603c4a21e8187c84d80263218045e7535787bd423bd0c44ce82458b02c5c0b180b1a0398839980ea20ea6076d83b781ed40f8603e201f881f8c0fca43f303f3808f84eab44f78f3f879fb3a4912740519051b026dc0f02ce96274c0f5b5157c2fdf63a8a1504193c8c9f032f0349882122b6a157e43400b530abb0563016a586801f42860e8b56469d232989d168abb02b04569a744918703e841e0509e83d845ebea30780f5089b75e034d9e4278814600a320a27028b137501fbc0fdf0737039bc1d5c0eaf077381dd00f7207c903e503f2c1fac0fd7229d03e9d9bd807f043c2213c813ce0f4647abb2bbc7aec0fbf5de2af5e50ac20a7f02a0812e4097432f14218832790ca08652464f81944194c06760693034dc1a8c0d4e0336033381abe4def4292028f80a4204d904db0ee450f328f1f423c22d69187e062027141384d1ad68d6e435c21ad81ade06b9037081b440dac06e606cb8271d11ce08bb04efa243d0bb004b6444bbb2585ad22e6c425a85d105d7817600bac4a1e435b01b000d8c0da60256303c8117c089e423a21110118e1c930a03c5d08200a11e19bfe4abf435b01b84138e88e7045d822f813be882b43732373908940d6f035c836580da43b25121f0b5a42ec084b50b8a4ac1036001b84138eaa570457822790872098e45e726cbc0b242b7a20e82984182b2993830e013d013cc0f4647abadf980ac229841f94841d053268a3f023c21690424a317f10912d5f50d8486b906ff0162911be3f1920570b5a66e822e1890aafbde9b988edf216aa13d03c1536a89b584dc747eda13d0783514e89b7643a903f703dec0f9c075c07d5a26dc158c0f0e507cb826827a039fc6fcc0efa071f83c1c0f0a0efb26d7a2aec8ace0ac61dfd4dad225a0efe854b485483bc213d075dc18708752446224cf8eb751cf60e7e076701da00ee40ee603bb495e8477a188997668937024e024e814540a2e051b135f50bf40bf602fe01ce00e74075803ad01dd81eee07cc07e783f681fbc848444db81995193e0d2606ab04ec00fe29aab198f07d4a670933e89aea893b071d839ec0ed03d4d1d7708ef66b7039b81d5c0ee703e48fcd02424100111decd6626aea1278127c0e3a073d4c6f82930395c0e980f5f07c383e381f2e0f9b44dbb31482b10b38c9aa68452038e01d201d2e075203ac896f475bc23bd9a78cd34055f82af85b0c09b726a0af5945fbe8431042f935089a868e37072b4d2c9ebb88ef839c9015839001d000efc07860f740f0e8200a26dc9a6c8826073b0e61439e423bd9a62873202422f5703c1534ad1c6e0e4f072b01ce43dd039de11de847846232121121d2066546672333d193e0ca6032a019680ce2068e0693034dc0d640652069f8346c9a1e89fa04fd81ec00f780f7b427c81939ba94f46c7ab84d0b26838efe83a001e181e1cc76066d13d5c02002164485dc8a5b02d4a2cdc57888549229d8cbf00a98c56815bd0b6a05b581cd00ea8077207e383f597ad089b70332a3339193e0ca6033881a200d1c06522672a2aec158c44bf0fa50f0665908cbc4341425ee0c44861c2660a2da816d60bbb02ef02efc0e680e6b03aa03aac0ee40f6e07c783f1c1fac87ec22678f5a1136e07d24332a3339158c0c9f065303c190ce20688032911d4625ec23bd99760e6e075703b9c0f93313611deccb5449d838ec1cf60768989b040066011322515760b4e2653229380a52072a02028b9590cca8c9f032f03499a17c1001993484090433838dc1c9e0e560399039a80e720e3f455fcc408477a12110cca8cce43342327c194c0cab0338835581a7e06b1020031d85093c093e04bb8eba8477b320c98fe8e4f03b283d7e626c23bd0e64076e07c3cc4d8477b31e498ea8739077583e5e626c23bd1cd4077107c74c4d8200223bd98d6849e049f038e809088665464f8fd6875d423bd98ce8867072bcc4d820033181149c0a4f03950b9592208199698a28e561e6d21995199c8668464f8329819560d56069f81ac4187cc2aa0300937b8477a158898988e37214c0484a609131006fcc08ef507c838fc1dfc8484582201de5825a3f228b7704004477b0a6021b2886a043583969136e20f91a368b3b4530821251822130a027c88ca60677819e88ac621000392217e513de4b2a0e4889ef0965041d062fe2122436021b090d6c06b906d7036fc1bde0dfb070f837f809800565246511b241cbec8c01c8d0591052d8100111dec0f0421a010d80a98868e468f2347d193e0651065301ab81aaf169e080088ef431122058102e045204530229c08a808aa038e01d201d2e0752075501d64136e4bc725f3a16448b5a4024452d816a50b383d830967cb73874da2b18530820f9073fac1100e82874444f784b2820e8299303a32848960e806c0435b036b8098046c9074324609095c067c467d225dd193e06510253035581a7c0d5e8b4d0abb05a7083e4157e0e9b54c2039fd157c2fdf42a08c89c96e68ada469321d11193e09ef14c9819f08a2a6cc2080088ef65a7a2058102e045204530229c08a808aa038e039ec0e900e9703a901d501d540eae43ac01d6408f408fa223ca187096e48abb25cb9187074dc2a581cfec5ad04db82af862ca8541107c8b3b45308475e106988489424a2688036021d050d6c04d806d7036fc098046c9074332dcd17fc06010dd201d1113de299318d181d19137604e042571147a47b856ea2b222a588b5a05ac45aba16400b240ac604db91d808ebc20d308068b3e0417045520311231198ac0a125064f819f00d5c0c57463d8190418fc0c6644e78b82518ee07464290031d80a08c77a11de8622643e12c810b6c0b6e031401ce00e74075a03bb03ddc0f980fcf07ed03f79860a93b0430e035590d588c9f0653032780cca0d3a2592016b116ae8591059301f510908859e02b012ca965e21e16136e0785507c89a200f2084d836ef0abb03c2a26dc157f1d460800cb024206024ec093c093e049f838e80e3c073e03b283b3c0edc077003b883b9d0808080f02d802d9c88c4861c25831159c0ed2b450915f0abb04db82afc908c1da692a843a924cf926b01d5e077403dc81f240f940fcb07eb03f5c0fe0caec455d813e495dacaef1ebc8fbf82c410b81dfec1586355526b5941684d60292028f80a420a461dfeadf99941c858807dfaef150a820a7f1eae0cbc509b209b6064f219410ca48ca7465521e651e3e8c9f0328832980ca80cab0334819c41a4c0d3706a701ac80cd80cfa06af833dc0d404a40955906b606d5ca848200a23bd1ad6151d49d021220088208bb0463811b80908882b459d02858092cacd6422201b39260c227a16b48c3f031012a010d6c0d6b06d581b94953485d102eb02ebc0bb005b84253025dd095c4a1e1eaf040145ad284b50b8a0b9a02dc2257c1e8c84dc253083d5d950809df4a8ea239c08dc044104e3a20ad1b8e884646bb06be8200a12d910360857766308ef45ad21889188c85a4037081bc01bfe0716252d884b50b8a0b9705cd03d19138e88af045f022ec94be05990555a10e494c60484424882ce8466437e516ad0b261090091a8284830984e74319c18f48c0602c80ade8200a11e116b485d105d7817600b7084a604bba3d19095c09c747aba22f811ce08bb04efa1b991b9e8d6f06bb035b81b2c0d7f0415a243d089010ba08028b5a43112129012ee895b04af812b80b708f5742e2830fc425a85d605d7928790d6c06c00363036980958c0f202100227908e8844404638724c16ac859c059d0315d22be06028b8508ef42d201bd00e0213a04a8ea231c11b40488024222ce8142c2cd3424b231ec088841e26fd005881dc98fbf827c8b3b453083f29083a0c15877fa858807dfb26b993ba07845978a1941194e8caa4f720849442448651032a032ac0d808cfa067b81a800d6c0dbf038c82d690c4049e402e2217140b708f46426e0a64c4302489e16b485d607a32a64c137604e0451da07d8477a11e116b48622462321e1165e28c9e4329284944244b17f064f832980d8086c1469b833381abe06b606b7835f80de806ce06ed81bc470780b9b1096a17600bac0baf19280243d09100441024222ce816ac859002c902aad18ae8c7b0633231dc531c3d1a778a1e128c383e9e934c8ece03b403b7c0ee449a08bbf43041d6e9118c894c42d524aaa15824cf438edef0d257492c643041f828f78475ba4463237b01f381e1cc95544db883e425942984083a0bfe4424a07925c3f2136079b0b2f1465308489193c86504653a32a91a0e0d5f03602327c0ca20654065581ad80ce20cfa067b81a801b5c04c0236483cdd0f4a862258d18a64c09b8052547ada1420095c118644e7225dd0a001c8b85fd0e3b073f01da00ee40ee604dbc6198523125591c760e7e03b401dc81dcd186675ba465e8c383eae0c44861c2493a2da8177605de05df02efc0bc00734073583aac0ee40f6e07c783f1c1facc4cf03e923c19136e2f52229ca2aec8ea2a0d318bf91d700ca0900d03288a610608806791091313600d8086b603d0a36b8532604c003d531b2435203cbe08e204004477b22ed081408670435021ac1c6e0e3b0727839580e640e6a07372201811ec08fb247e11505152c0e3f62d682d5d0b58859204db82b1841f2452722a901889188cc56053440327c0e4286ae026c0315d18f60641108048fa855d8bd3e47a4834c8ebc10290bf30d2743288355c61f42afc157c0e5a44db8c5fc2594298416768fca441f23227109129a20424a0e3f5bfba1b010d848541035b01ae41b5c0dbf06f7837ec1c3e0dfe0260015948d920e4664600397d91940c3e46ab2355d193e06510348032f81a4ef98216b48c4645ff01c91634629930ac3226ec90ca8bae671105a402ba11b300b143b790e4d0400645722938149e076807af83e380f92c77a455d82afc0f7c89b790a948a0230e03e9d0f08b42222d68158490ac32f118b29142116ae85ac464f93ad84db92220910e489b43e4488ba44a922607e483bfa0ac0477862c48efa85ad231190bc205e20318018c40e6c075607d322b1a38641ec01efc856090a9423e8607040145ad212840944094604a3838f81cfc0ece076f83b9a2b8c2d69188c85c205c3017e818bc0c5f039c839d81d6c0eeb07cb81fb016ec0b7b07efafbdd0c3807866433ad68e4334f5d07d541582307411e17e66c8600270a485c23a4100508f088be045d8239c1056890f453d0fc6d09342bfe157d147209e81e1a0800c828424f024f8127e071e039f03b3c0edc04040407816c016ce442023af0834c1d74900d0477a15586088212243af21b0109b006b604bba36b80ce2867242600327c0ca246c9032e019e00d4a0cb606770351c1d7ec520598126aa843d410018ef085260527014a41cae074c07c391d7841a6100d209f8100516b485a414c20d1b44244a125036021b050d8486b606b781ae41b7e06f40378837f88f3a47a70975a17a00bf0132445d791ff1153c055221682d5a4737a042102c508eea3bc91d78827e20d3080691f501efe847846232a6104244a125036021b050d6c0d6f06df81bd00d9c06f123ce91e9c25d68c6642fc11f7085a08ab742ad2e6f5112e0c8e62db047842a882a7c1e74b1a319c48c83d0a22243e159c0c4663af0c5fc827e20d3077daa6104244a688109281b010d828f16435b035bc09b00d7e06d5836b81b7e06f4037881c001c3c04c0236491e718f3a47a70975a319924f80a9f23d80f3aa3ba0d568200ac68c5326320f44dd8144409c084e14210226385ad217a80bf28be6099222e6c0b980f3a58d18a64c913c27bc79d4100508f0c7854633817a80bf28aa642aa22f980b20207102cc021fc121e882b42488225c08d8188c42172142012d684f662e112eb42f4017e06ad242d042ad21f0510fe0b361a1b8a8ec553c43a4543c13d077dd1dc90e580e9a03e2c773864f8cf682ab45eea3b4a13c409e809e6039001d007e14878217808ef7a3a831d997e041e0a8ec8c7420e41458903a00d08a2bcd153c61f41c1920151d5e1c5490980713a38ad0d6c06bc03603423870321c110d6c06b903600365d9d442afa305411e1188cc745458d82c7c0f04c747078da13622dd4110862ccd1468e8607208e41472063171162e2f051c811c9c074903b201d981ebc07b603dc23dd88758c723239222a580ef884f42393a2af88c148c9e507c8327c6088068203c4a13608ab44f8d09b027e30f13461c0f630abb0563110283d8c2d69188cc70a45bf817000b8205e102f1039a80eac077107ebafc150c38470e455d82b1888143e9a8e1842ce1f4d20d3192c85f98200b1bc9104e0414071b81cf81d5e8eb6237a11bd98dee8a9622c631bed09e81d020e808abe23052cec62d2d1bd43a74eb743ae50da2247c2aec158d15b6080088ef6361221a810d60e3b072b039b90e723de1439731b9115760ac68a8346e122a0a2afc72d438fd09e83f2914c2083e460882f4f0965041d07b260e5f509121b010d6c0dae026011b241c8cc6cc03932a64c3924307c203a91837b090b5a58bd22fa8658c851002fca176104ed1aa01fbe0ee703ba01f280fb4c6ab635cb1871bae41e1109e83e11235903efd08e20b0f86053d7963571177465e2c596157c344f1d34462fa18787f087d3a2afe1d2c2d698cca4462235111a81170f0e8e16b48b867def466f230c8eb740fb88f0e5f0883ead158c3f29105c0a61041f2304403c92ea3965e286504653a19440ca80cfa067b8c97c644e2122509281b010d6c06c506d7036e8098007a548cc0f64c188c846018c38a64c634604dc023a231991eb6852548ea0231c70763ef6696504f1230c8eb747e148f0e427903d6d7c220fab45632f018200218708c60893b024f024f8127e0ecf077583b598840062242ab015881d74a0f9231a318e1152c304403af2136012ee867143392339919ce8c9f0328832980ca806900357033b81a5e0d3a1cdf23568158e31ec1bfba29fc187c84c4431a453e83b4a2afc25be33a38843076c5a3682c3c84bc1d860aad18ae8b9d14aa157c45317ae5055e881545ee230c815888c38461b03c303bf91dfec5c422bcafca48bba078045879097877b42afe205413d08c25180208028b5a425081288128c09470777457185ad3182d16ec0b7b18bf8e0f5608e1b0a8c1315ea65e2dfde6feeb2f162d2a26bc09b020f91810ac11013de1e228bfa8faa455fc40da2e08f8447e48c5ef07cfb15d568da0b0f22d2af64d84be09af028f0fc68795d17762bac100516b48a56052b82e1c1f34077e427a015887c220f7e62ea03ca9135e45a58af9076a455fc56e864f2194919548c9f0653032ac1aac0d5f0350415185f5011307418b2474c61067903531b1b82003172914dc04248b090abe1bfd02cdc14dc33c34563c583856301e198c842f2831c4100516b484a1025102518128f15c663d23bfa09e83cd85eae0f844194c0d07069b034e81abe36b45978b14c5157d16961a6e8d3a464f832980d5c06ac21553d7da15505b88477a1889193c86504329232a968440c9f03288329819560682069b835381aac069a06af81a80657a0c3e430f216e16adc060c0dca0c07854b4588826c026bd888413d1f815160509e807401bf331909dfe0a87865301a582bcd15ed136e074062988cec465e2fc0e136e4531107c8c1108aea31f10ef332f11f81a1360135ec0b60b780b7e1f790ebba205076aa205074e83c523c9d17d4c51688141f42083210f2881492df19d1c46ca2050e9b85e382f5c33be1c860c448d2e06ab11459187c861e46af231a818fc06510595a1a680c023eec167f33b9198ea433e2a750aa9a0a418890d100d2e069b835580b588c3e463502cad0c02056902dc229bc543c10010812440a1cb50622462ba3068842cd5c0311413c625a4188916d605de05df90c11192c44cf228a07d2864f21949193e0ca6069b835581abf145a688e3a681a27b44a833c219e5193e0651069b835581abd145a0c4484c544c3a31b85e74fc9867788d37461f21879193f14567af430fa0c030a660c4485b405b582ef80bc005ae02d88189086088c9602c29140878341a201a6e0d560547a16b10ad230fa09e809b705630fca408e220f9226c0bd4889e4a6dd5978a327989ac0c9f06a703558cd5c23bd0fbcbd9303ec3136965e2885f064f219410ca48c9f0328832981a6e0d5606878333816ae85ac461f22c980ad204844d93110398220596c3c74136060881e3a11de8c9e43292327c194c0d3706673410854b0bd4889768519051b0f5a10cca8cce464f832980ce20688032902afc0b0a44bd1e0d0591052d91ef997886a50d4f41614157e161c03ec211c48676410a0fbd447842c0112a91d9c0edf077301dd11ddc058504dbbef5a2529128d0f7285851d6e8f7b8737a1615f82512401fbc0fdf073703ab81d5e0ee703dc01f240f940fca07e583f5c88ee07f062492160a17b50bb50b030c420b0b122608a40e37039f01d241d4c075a86074307223110eb07bc23ef71f8290c1475ba0eb707cd81f380eb807ea02c110bb585fa1f8675ba3ade157f11a61fbc0e6e073783abc1dce077403dc01ee40f9207ca07e5c2cfa22e8ed68200210902345119d09e9117e88c4440a43b401f2575ba3e6e12760ee75d6e8eef877d83aea205410011276049e049f038e80e3c073e03b283b3c0edc07710773a3bac0808080f02d8110840b2237fc02d6234dd0d388d3a469da327c0ca20ca6065581a400d5c0cbe068f0351c0cb20684089a110d513d404f4052dc0498311211c488440c576216a23bd6fe4848a116f12b043112676110cc88ef426c02f3c14b637f2454da1226084c180061f5107d09e83aea136e0eba430f225dd183e04d804d783b190ebc8ebf427b0286c0ec28a06099c0158841f23838660d073903ac908f6169c23bd88088482048301ce07c2238fe11de862261d7b0ee8877684f421ec213e813ec09f7039403a3c0e920f5e03da01ed80f7087ba07bb10d002a640b5747b330f7587ca32f10d08a11c4681804d821b20789864f232a9193e0cab0344035580d40436c0c3d0f67423882c3c81f689ef0f390400431130ef917ec075805af016c82760948906ab2355d1ab48c9f032881950193c066e068b0cbc4151e8a8e452f0206908521b234970897a9ef821d448680687e87670ede0ecc0ede03bb3dd687ef03ab80f700fca7bcf430721828eb741ef4f84686e243a921d321d980f70badd1ef5040142090fc10737c3aec874487ca5d6e87cea16a03f781fbe0eae075781ee41f940fcb07eb81fc185dc927519ce1053c737c929d4953832981a6e869c434a01a58193e06510346034781a8e43104200218890b220a5b1c120cebd0a9212856102ae820861c881a42f302f2c10ee0424029d0af1018ae85b843080af7873f90d9d0f0a078103be4368830702bb80b70852e150f42898479078503be01e06169c13d00ac41ee4107c90d0016ae8b3621a72327c0d040d5608ab21879135e0c1f079321e9908980bea027b0286c6082114216b48c9e034f0cbc425121a1142dc226bc0b8a0f2642e22113017d40baf258f0d37464f832780d3c32f1257908ef4783213d0863c85942195a327c0d100d3706ab02d5d0c3c8b3a0577012117a942a3a080088ef464f0199465e20484459d02d5d1a748ca6034502a39757a2a3e080085ac469ba1a711a748c9f032883298193c0d1e03450cbc423debabd151d07da42c4bf0882002164414b633af5d03020690a742a1e75ba1fa67c283c3a75ba1fc675ba3f6e192d0b4e1fbe0fd707a3227be07dcfc2c2dc411c481f685801f08a2afc0a33058e09f2d93a1fbe0e6f03e503efd85c2893a04f3810c9987c1d0008e20ebb216f83f7c1cde07b903e503f2c1fae07f047dfa13e40b1103ee7e98c15a0f0437e6077d03c1c1e1c84f9032701e180f00bd177a8f3add0fd53add1e1d0585213ac2c59f088f078cbe84018278c25ca12e2291c0bf28e17438721ad80d780d6b036534638200a2d69851e852a052b014b00f84c29e428c843650cca8cce43342327c194c0cab0693035580d220d3f0358844d0855207c042c8905a426f692d20c450b0f030f230f9853a8c171ef881be91e9e86b6046f837ec57f4f8443bf430f917fc0f3b42300572830032c08311233390cd08ca606558f61127c8bd7d435892d0a14622afc850e3aee850c8abf21438782855f90986098c13d20b1d0a0085043e1118f84276855f8eae077d4146421b2c27b455f9058c77d42afc82c6412d84ef05040b353f2203a0425c8200a11e110dc086f03982d690157e4131422721b090d720d8f213283979161e425e0e4b4240428c828d87aca1c821274339c704b04f6825d09ef023008ee82389080d1faec23e07df22afc84a4858403ecad69611fcd6948262c23f03ecb0901126e0519086ca3339825a0ca607ab2d1b40d2208df023a244d0115f00926739072a161f0376160d08f209e90566157e413160a790850846c339c84570a2e028c843650cca8cce464f832981aac06b2069f9058030f4cf0d253a9275096f90589194c0d37434e2145813cc0661034881a58193e0651056381a301a3c0d6620bb0152482c041de1875040042c88296c6ff84206094eace701a6e869c464f81944150e868c068f419d828cc1489c08ae7f9c02c100182d08519028b013d013cc0abf02c2904c524ea339c096f8df98838a0fdf20e63053c6786929d4953832981a6e869c433081a440d2c0c9f032881a301a3c0d6620e08152482c00c3a60ef30724563c100111dec1d14212011a1124e081a42bc220b808300539054d217182dc410010af48af648878109607b43efd8216c1b908010591052d8e8206fd62a1e0f0c0ef6477bb06ba0df429b882ecbac1150f040043c0303ed161e0eff452d854c96ff80a87469ba1094193e081a4348020bc2268dfca0800b3c3494ea4a9c194c0d37434e21a440d2c0c9f032881a301a3c419b42c88296c150e8a6e0212c0f7823c22d691dfe8ac702300158868da20f9083a011d111b4417446b5a35b90d7086ba435b035bc0d720d76036001b840dd406d106cb81b8008a2bf2e0487a11000a4a843e048f0d599143c339545cf338c99c31057cd8d41001080288c70237020ad082c081a421282a1d15ec852e335906017bfd413402c282afc82c641590f0140de75711275096fc1518307016e10c448c1a1ab70315d0bc8489a827810d9827b066546672327c194c0d56069f830f96adc187a0d5c86b1464f832ac1a6e0668086c929d824e043650cca8c9f069b835580b220c3e5a1205a98370afc8437146b71ec7433390cd08ca60655834fc27c8bd844358b56e82ba0161482610472157f0412157e4122820908df08ed06654667219a1193e0ca60655835581a7e06b1061f2f7c430f41e197bfe885f0218824dc09384056157e41046084224dc09380a36086ca1995199cbd5c064f832980cbc0691089a104248049041a0fb48b0f81f7381508013ab81fe3103ed161e3bfe820410d96881066546672327c194c06880329034fcd42445406b663f561fa640dc82a48e82040d503711faeb5a581bb0401441f04ac8311216447e3890d94332a33390cd08c9f0653032ac1a6e13e45ec22f5f50d6205a94300031f8895428d9eaecff1c3d1423bd0c44c0a44483839381d1e076403d703dac0f7087ba023f0313c136e402b19ba01ec51ef48abf064b016147b5a0f6642c88296c818284f40ef9077c605aa327c0d100d560547a2a1d187cb2f1421884a680c02cdde193c0690034c81a7865e21134095e0e359151e85a94a992180437560b3f451b016e114de67da0c44c09045fb017f00c52073803ac03f79136e402b19ba01f510fe28c9602c29024c7b5a3eda35569b2560058d268477a188980ec8b1702c601cc40ea20edb07c301f881f9489b719ba100ac0fd287d0464b01614157e05a9469ba327c193c069e095e2cbc43c0c188980be85de05df81cd00ea80fd644db900ac66e807d247eda2afc192c05851ed681f610b220a5b086a247bd7ad091f30d1d3f8b44db8403466e83fc3464b100ac809005851ed69014c80650032080088ef4205010d0086c072e472d22afc70228519808d0866151f0e3a073d400c8200223bd8064400a421a010d80e5c8e5a455f8164414b6054c468f2347d0ca20ca603448f6117afa8ba7150f04004477a2298115408fa074db009074f41005158c04515faa0fca410fe39d508ed0622455f8164414b61b36456d214641a4c8d27464f819440d3206a9035701a240d380d571a14016a50c3c8a87463f02cfd14de30aa7b5b002a23e643667fae8937024e028a80a320a36086ca19950ccc8cce43342327c0ca20ca60655819780ce206880693035580cc00cfa032901a441a7e06b1089a010010b0a3fde1ff1a24f80940080f0234813981d8c88df1a36847683112f464187c861e5a0b0eff820022938149e040507bfa440d169cd0be7f9e3fce477da13d07fa23f270f7d0a96055fbf149fe387619fe4213d00b0a3f021f088fc9c7cf43bd968dafcce157e0591096fb4389fde83adc7b5a3d4707cd83bbdfdccf7851cee8519051b3f9d9fd7afeb50a3204f21d6e81e951eb6bfa845838db303ee4f6b47a8e3c3a7f4c3add1fd422c1c7b5a1f727c223f271f570a36086ca1995199c8c9f0653019c40ca43f9c7ab939e07a893f991ea382c1c3ee4e5707b2686c65e6c0cbc40d6c0792425f21e951b7e04a40503011806accce161cdc0eae077381f247eb284d60292014846fcc84d904db01e651e3ebf7803f82fbf90a3210d948073cd8864b013d01e8c85851e6c2f570194c10d9068381a601a6c0d3a06af8f8446d68b2f1442f832a968443c02595e832ac0fb48abe0dd201a8008c005b84a148257c4bbc19c44bbcfd340fe0bf4a1e8d06c04888358986b5a47ad0d6c08de046d81b000d8cfbf67750fcf21c4e916221813f33436321ad81b7e0e27182b0fbf978780519051b043650fb487844583bd5c82c28fc9c1f4ebf371d5c0784828c828d821b2bd5c0f0908ee423b222ec117c08de6bc704784623228ec0a080a075a4b06c64d958d8f82b0b58b86ab2d13435643e790b0afc0a09ec3bde0d6c0d6f06b581b280d82cf4a0b08f64a11b6fc660ac4f7f6112e05a10228224d9342a1b0208008a4e052783e180f8c0f9b43df2161425362a1e0c22315e1dec84f40f4b07f0427c846d5e27ceb743f74eb7439e4e104df5cd08865e2e1fa0b0a09b77de53c4f77fb0401423c223b908a2841e048db3009d6e87f28288198183bc2da3c09f2f5c67de005627ddb051a051bbe148587909782ab3ee9831121838183463f208e23e1103b52fb8d0c3804f465f507785b47813e47db284f212d9a3b1d5a9288bb16abbe898311231190aac32ca1eae0f8507ce08bfe1f442f5e55b208541053f8217c65e2b2c619138f9cc193c865043292329d0ec08c9f0328832980ca806820693034dc0cc00d2b06af81a487d2a3e1e460b818850b120ed75f4f8315d18f6059c050b8184818cc8b5642bca473d1d8e85ea02c80231c13fc0c7a44ef247d038b418890b240c6b12d9a2b69239e91860457814205a763b1e0c448ac742b402d590b380c574635896cd239e9186028403b1d5a6ec83e1db4bd1702c403b5d70fcb2f1596301941194e876043288195019f40cf71f3981885182e11944284812b809b8273a08f08710596207129f2f83b697a2e0ed75c3f210c465e28c9e4653a6bed193e065402a0819781a4c0692089a148c8477af5e55b208a7f042f8cbc5658c325f1913832790ca086524653a1d81193e06510653019500d040d370359019801a560d6a06af81a487c5ebe3a463384bad178e0bd7075f214000c7091cf459510a383112315d142e061208e7a3b1d13fc320f52d9ab5251176b55e0c448c465f0f22b1d7c480c57463d81670142e0c66591486428477a319c0b2412eb45ab22f1ce05423bd0c448578457b2167016740c574242211a10a02461a14560a2f1e56b4929effa1920192c3e0c455fbdd68200223bd7bc20abf1d5c2229811540e9703a903aa81d5c8eb75bf93998855fbdf08299056c822602fa8258a0b5a46d5836e81bbe06f404d5a152864a405d812dd3d900c453de01ef28f7587570bde74433838dc0e643dd91cdd3dd61ef0bab8822901c700ea43dde1d5d3d7b1cdd0e4f03a43ab89eeb0f76475ba3d7b075bbab8827a04a6c136ef7521c760e7b757104004477af6e908680436072b0e0440e5cbdc9072fabd3ded6c4ab87b7a0c3e430f218386adc85b84357214b80b8c0c9f03470a9a83112355925481ab2080088ef5d5c22298114e08aa074b8dfc81d3cbdac03a82f6b513de1d1268daf64e255c3d9e4307016e10a5c0a87457702d5d1a6e8d3a464f832980d5c356e27c90622430f235590d588c9f0653034a80d5c0d3a02bd24a782d642c3dec8c1645ec444805cecc30781836d5ae25be3303494ea18791a6e90cf6add05ac469d232980d58d0e20d58187a0d5c8d5f464f832981aac316c069f8d0509f24eb7473bcd58430f4cf457a92e6fa7ab81212157c37e87ae53871455fb97d99789a4e82c102c1c1db4bcd61daf05a9469ba6b01193e0c9e65e3062243150315886cc219c0e38071e03940395c1ccc0e6b039d043650cca8cce464f832980ce206880329034fde8ccf5387aa0b95c42c1073082c102c1c3eb416083e14146421b2bd48466725041978c28d97c84eb750a320a3602c40f4b110ce071c038f01ca01cae0e66073581ce81cbc90d94332a3339193e0ca6033881a200ca40d3f03902e738160e32f1358d33744293039581d2e0ecf07c781f300f80bcda4332a3339193e0ca6033881a200ca40d3f03bf22c1c65e238da358d0401456702c3879ac3add449b812700a320a361e8621051ac24100511debcf144130219c0e38071e03940395c1ccc0e6b039d01211199c8ca608d0acda11c0c87055e6c01ad81aec07224392a1b840e2006e074153cef03bf39e09e6e0f3ac79d48e9772b90e5672b93cdb46672329872b8840145ad214a80a580ecf07c781f3079b00f3b5d580f178293395c99af23d780f8843660ca432f13323040145ad224ec094204a204a30251c1c760e3e073d839f80ecc0768076f01dc80eec3cb3428c828d821b28cce465301948234cb2f11e5c21d8933220a3b1e4b8ebe997881d8933220ebe45033cac875daf2001d7cbc991e56228183b14473d978c11e1188c852559ba81ba91bac8dd7435b035bc0d7206ca06fd8389c1b6c0d8f02652132517ac044073950a3b03b12303808c037204370a1b891b8c86b606b781ae40d9406e9071381c641b1c0dd60388838bc11d6b3340310acd3c11b606160a253a8e426c0cbc5193c8652464f832980d040d5f08968f15478de8a3b03b1211806e40982811dd052544ff0f19109e4076248ca03b1d181c08df1ace0cd9c310c28e978bc86b60363023b908c01d8a0c4486e519b503b1d0a12050a03b02315d18ced5ce0dd48dd7435b01ae40d940d8f75813add073703ab81dce07c903e50f0e109f2058207dfad6cc22dc1164084b844ed0d8c86b606df83d19188c8c0e1aada1411af2c13e4782407845e020f0a165e2865259ce032981f4eb9be07dfa4590240205611ac4b83d8200ae5c41f4e856110928ea381e3e84421e0d21ad81ad6213b4fb3222fd0a0411e10d800d9b044fa225c121e845e0282920b855d8f01008028abf07d3a849462fe383d436021b090d6c06b9109da363c8b3414846ba83d1a673805ac5aef828e913fe454a77f61f6a0830206a08e204f91dc882c1c777a0fbf5dd8a28dc0a28051803c221360135e0f1f43ccaef1565e2885f025c032790ca086525bf42327c0ca20ca6055d82af8157e05410693034dc1974066c067d033381abe1024444703e9d0d72317f10928363c11dc84765abe822bc118e0f574e49813a516ac8aeb15b538711c2083e9d0ac231651bf40cf45146eee4e77628784426c03c7d775037e819788e5c41f4e844202b08eea4228c1e11774a0fbf5dd40dfa065e232fd1baebba69092b589855d82afc6b163e9e774637e877270401423c22aec157e0fa758bf8849433e686c0436121ad80d72213b46c7811d96b1a3d1a65e21b1767a304d6051f014847704bb2042b2a37bd0df086f9435b01ae41aec06c606cb81ae99bb43efd0b023b771bf40dff0737c8ca6069f8dfe1bf3435ac0d94d5f615763b721bf32e824136c3c7e080288ef423c22afc1f4eb7e6426c8cbc50f328c9e432821949194e8c9f0328832980ca80d37067d033381abe0cf708968ecf4768a86c646c72363d0d6c0d6f035c835ac0d9406ce0361020ad10fe089e444b8243d091008ba0242212411674a8ee11dc8476446383d1909b810c5446d0ecc87abc10051036044a1d98a1ad80d8c04764463811b81eae84dc027911828477a11e10d9406d01d928243d09100484459d02d591e8c859046ad08ef4248811b00908b707126d0b5a42ba02c1c75c48abb055f83e9d6fcc84d91b63a10c465e28541064f2329d193e0654032f034980d2411341d7e2237808940a7a023b21b190d6c0d7e06d5837ec6aee842e457f216e40c3225ae080284785d7321b191b1c8d8f435b035bc0d720d6b036501b380d84082b443f82279112e090f4244022e809208590685f08ee423b2236c218a3d1a75c00b0767f90b071bf40cbc5bf34100516b4864e1d05a14980a540a56052b814b01cac072c074b83a681d9e0f5e03d801f100f8a0f8f03e401f301f34041105bb816f874c009b702b13abf852d8ac78902047887f5aeaf03bf414e8947413e475280f7e5d5b0ce7065e2e5c60b000b0702c101f010f84ba9f75450c0e0503011800ae486fa46fb237e90d6c0d6f035e036fc1bac07110372334286232425c7532319a17ce061602d00477115f6924c1bd70604079da118011dc917c0ae50a961d3322c1c751a3044078ba1361d04c10c465e2854002a1032790ca48ca743fa23f9d193e0ca6032a019681a34069202a402b1c1fd487f647ff83ff80ffc0ffb07fd01ff01fee0ff603fd01fe40ff00fef07f70e9a509840442043d8fe69ad58f3b864f2d1143294c1101e2e84d81d04acbc56fd0d3fa15760abf07bf226dc09f2077e582203c5d741804d807952e825150c05411978ac97c644e0c9e432821949194e8c9f0328832980ca80d26069b835a81abe069208968e8b4747a12eb5d0bb4fe83112319c18ae8f3b5a7f21410641eb5a219192afa40b2008ee45ab222bc0b38113415b5062242c4816200f8087c25d0b817e525d68bdf06338315d0b380a17032122d590c240590079da3d3d0a0832324287293e8311231190bf005ea0633231ec64360c57591c816484d3e156a6488c8226afee7f2140cd56e0984df8e0800882e73fb04004311220b8105e0418054da2b790b8c43aa24fa15260830153272b039c842c0026dc73ec84f96b0904f9023c2311973de89fa04fd81ef1ba942d69188cb9e545fd02fec18bc0e760310a160822a01f8273a88e6707d7a16081f76b368470321c190d6c06bc0363035dc080288ee423b222fc11bc20ae080284785ce6a21b810de203e089d0abb4b6f05821cae0cdd03eb431996690243e73760786077d01e0866d08eff43a001c8009f2058921f90d5f700d0534043f8aa79cda239ac1d560f6e07e381fb072b81f62735a84fa039401d240f680f761cae0f669ccf22c580e64075203b703e1c1f9e39a202b10e0fc72e2b5fa65e2b83f19ce015896bf4e6610e3c073e03b283bac72b83b5a72d8398b472781d201ebe0f6a07bb8e63872e205625b0d32f142b10ce716c34e5bc136e05621cbe2e6111cec203e6e671ee842fd01ce40eb20f9707e70e5656738cbc672f0871c03ac8e57074f496dc3dd085fa039c83e5c1f9c1f29597ea28dda2043a7d09f205896b090abb1cae826dc4b6e3966475b395b8200a11e14b6e395b4455811581d3e85891a3708ea855fad86827cb378855f896f56b467ca6188cb8ff42fd0317818be0739073b01d641d6c0eeb07bb03e5c1f9c07ec05838e40d720a8abb055f8d68c1f54b17f03c3210c410be32f1464f2194909f212ca1a368327c194c2122509281a081a6e0d5f036021b0566ec112d035b035bc0fc086ce1c92a1360135e079149ae8f36823c21889721e1015424402c98121e8b56444b82cd80b383715062ba3d690a0204f208c3028e91e6c850805f5098c18bd411e109220b3a0487a2d59088205900fcd81241140e1e926fd032f10f0d07865ad18e1f9146ee12266d08e06438221c190d6c06b9035e01b000d8c0e1706cb835dc71dc84fa039401d240f68e1020c44b8d242db02db817ec05fc039c01ce80eb0075a07bb83f3c0f0a8b071c6dacbc5193c89b719d437f59c6c22aec157ed0a671ac09b771a70a5b0d55a431c547ccea03ea4e30d162c073203a901db81f0e0fc703c122c1c718a387e428d028dda494cbc5707edfa2080088ef5c5aa1148114c08aa024081c700e90075405838dfc81d3689b7675138b14433838dc1c9ee102715a8e6b075583db9c204e1b109ac0a37028c0e2791ccc0ea603c0a2c1c09b009af1c1123c690f2c8abb660d0b071c2d0e1bd09b009af1c46ae17465e2b7e8455d82afc4b6e2d860cf9a1d390e84935d1d0f04005c3f21278127c071e039f01d940ebc897a4673232981a7405620a9909a203b4ce10470e2056218b28dfa06ff833af434f234fd193e0ca6069b83338d7b42afc14b6e08e1df4072003a033d29c3403be80e40074070810b071c30a39981d4c0f6a1c1122aedabf413e4136e385a1c2ba1c780e7c076567a50e5703a603d7d9e94100508f0b8485978adfa115760abf12db8b618709688ab022b04749c242cbc56af6dfa20800b2fd1c20815886fee37e81bfe3402855f1a4e84dbb3d2855d82afd6bf47d38200cc330200c1005085804ec08e104784623235ad0d7086b6035c81b680dd40d97036c038a80a4a8a1b0287028780982090f59d30c668279282799d28400852db8079bfe0a8f83a883b6c1f0c07e60d0fa1e051a6e8d3a464f83298193c069e034537f8841788b782632261d171e2f3a0b220a5b02a621a391a3c8c9f032881ab80d38112d2a650a6e150f112d678704004334834dc678e85aa4325028bc6fd4b7ec5789068848ec10e983482d114348ccbc59d7cc5941df4d5760fa88c9f06931aab82c88296c366c8ada4896a433c6934ce1c084a206a225a91040d5d06524d39b3b384db878482c90b35c6334100516b4847108cc0ded1094204a204a3838f81cfc0ece076f83b980ee88eee03b121de16d1e37c842c0016240b1032fd076ba3b690ed48ac66e2f36c2428d013c81d8eb6db04db83b69232808df04ef21b950d6c06c6037501c4011d68621445d826f85aae149616b48c465b882de450b840bfa05fd8317818be0e76075b03f7d0f48864e1bcf0cbf46b460faa45630db1c3e52b7166a3305800583816086d84862147dba1f8109e40e26423003d690d7808df33f3375b073783abc0f7207ca07e583f5c1e8cb77942920c1591c4e8e2a4715a1ad80d7206bc036301ae01b3410745baeacdd80b043efe6ed43769197e8db1c1f4eb40c0d8b8a61020e8299319e883d5d1f7e84f202c436c29baea1600160e05821b6121f691f7e84f20230030381eae86191aab08ee997e815847d3c19380ac4047846232dd4113f409fb03d803dbdb27414956aa61baa59c6047845ad23119176c0bb71b8f017111c0c86b6036001b181b4c06e11b9a216386e70858002c48162065fa36c707d7adc587ddcdb090a3404f21b6d91969b95372e8200a11e110dc086f1ad2089f8200a11e1136e33056afd0401423c222ac08ac08ae020701d15095804e2431008eb8230030384e3c3a681e76b5ab45838cbf46d8e1b17361936c70d8bb3d5823c21b280da0090f42872dcb83e701fa80e7807a543f823dec0fdc075c03f93705859b02c985ab4dbe90b0032fd07d5a26dc158c36c70d8b869386a9684f250a936c2428d013c81eb689b71b748dbac6dae8d37469d2327c194c0c9e034f01a29b71419956dce333a0d5c8d5f464f832980d100652069f8db6c0fc2b6cc03ee22c1c675eb2fd6db10582197e8cf451576db1e6d9607e159c206cf46d9807dc45838cbf40ac40fab483a2993823036c682c106b5965fa0562055f2d90846f823ad0d8c86b66b7334920cc8a3298199c0cd6066d033ac19de0d07034c034d81a740d5f06b3b6a98477a188965fa35e2051d227fc0a000484462ba2cf86bc02d5e6d1ab68f1b4e03f7c1cde0eaf03dc81f281f960fd703f82d764236a1f6a0c9c07ce03f501cf01ef607ee03ae01fc86b82366043ee2160823081f860ee8864e0ef1040145ad2d96509420947071f039f81d9c0edf077301dd11ddc076243bc2d9ed160e32fd02b135d5823c231191dae8c0e0230013890dc286e2437221ad81ade06bc03650389c1b1c071106fd023ad0c42b66042c103b6915f40616046d815c523c0319a65fa35e202b1028e96b5809ff028013cc823c231196c98363a44fd027ec0f600f6f03dca1ef01ef6b36844db928c823c2311916360b1e03e281f901f9687e803f521e816b82336847d7a3819181c0460035b01be82b8c10056c68841403ab03abd6b081d726c5407a5439283d190f440f3b03d20d70466d090fc1e7d040145ad2d8550a540a56052b81cb00f9007ca47cd02ddc0b7c07ce44db8d6ad160e32fd02b103df96b5833bc6aa30b5a46232d82917f40bfb073b03f7d0fe486215ae0845b87dbc100508f0b5fc4437021bc0e6c0e6f439e2d69066d08e06435b01b000ac4227e6bf4b57f1faf0c465ae301fc16bb207da4230030386ba889fe0282028e96bc4858207dfa23b90d8c86c9435b01af01c4e0e26063321858310c236d9804cbf46bbe8abb6b5908ef431126b5834740b5743209b9085838cbf41f4e85611ad61af585ad21180181c08ee48b7036390d90862146b7835d8175c06e203840d5782ee4d704136e35c25acd33689adf87dc85838d5e8d7ac2b3808c035b642c101f8533000d6b03650d6259e94cbf46af41ad669a306e1437121ad81ade0d6b0365036388f4c2af932ec100516b4852a02960207c16ee904a136e3f5e136e39be136e3f7e08f0849904978114108ec91a70d8508da08fd84768200a11e11c0c8704438321ad80d7206bc03630365c1aee04764477222ec117c43b6424a2122436021b090d6c06b906b5b37e8200a11e111560456075b346f82b12ce384db9ee4823c213d896742aeccf9c2aec157c0abf42250b5a46fd8381821222bfa188c8dba0713b33f8593818d054bc18891834060e062ba2ffc2dc4311918cc93e923b90c4644e3a26fd0c1214061377062242d6244085abc2e6c4e3cc5941e0ec92608c00c0e0310a13850c3226ee0c4286c9435e0e26835b038199b44d3f947f20ace058383c5d48ea6bd66a18056216c80cc6467a21ac005aba16b10b2035191a9e2d3f921d21a724d851a9e88cc031194ffe352307d5a1e950eb829840965041d04170299310928c11063460f5b43c9214955c12198942840319923788c7b028820808200a11e1176c3368438221ae41b2e211c445581159025c2d69188c85c205fd02fec1d6c0faa43f921f810c9c04f90d9681620310c2d69188c858005838160869de85c205fd02fec1d6c0fb743f92193809f28ed608028b5a4295014b01d34081f05bb83df90f8087ce479da13e40c9c04601822240f8200a2d6969a2864e027c8d1d50a54052c074d01f011e7687c24230030380ae486fa46fb237e90d6c0d6f035e01b281b7e0dfb071381c641bac071103720ccf59a141f381f5687a543f0a1d700fb8856004f781180230834b14338a327c19ec067c026e084ed530821251a3684b2820e831a3035b01495532608eb43600c7bc1eb688c708c10f3784bda256c69440f374cce812b80f248f5b45eb82818693488df05f3049e026f2d18a17d4349a03c9266241eb688df050d849dca80c2f5c140c05f9470d24fdd0d7208de06c788eb8200228ac145e112d48de0473c0d5c8d5f43582327c194c0654066d81a201a7e1991025f225ed4b788b4f1a3d220e8129c1ac30a8b0400440d2253d085205ca0a8b0401423c213e466ba88ab022b023ad230ecda20d8c8d8f435b01ae41ad606ca036133d2862322fa80a20c1161b0ecf4a16b485f94975a2fa80bac0596099222e6c181e0c7a438b21c610d6c0d7606d7036dc0982472617ae4f22158c1da60d10868a464f832981a74d0ba25fe0a8e429c340e834f234fd193e0ca6069b833381abe68ea34ea339c095e016b116ae92be464f81a20d4244b6cb34434dd0d388c9f03288d0b51a4e060002c9056c845b8ada855f33d4831121ab8281e8c1a18af0abe62cb0622461f218790c0047e60c00af121b34cea20c448c9e4329232a9193e0ca60655835581abe06a0061f218790c020600630306010b71060918cd08ab022b08eb82d624eac5abc100135ba206a09ac0524051f01484148c340544db8fd69a01a26dc3ba426dd9fe4cebd3614069e440d26970193e6bfa1fbe0e6f075783b9c0f7007b903e481f281f940fcb07eb81364136c0799478fa1e11349c1a8f07d3a1584362e33d603f82cf6433229ac0198c832981e8c85ac45aba33380b201a7211de87da85138145809e4b31609e8c98221d26bce0cca06ae3475056233e7040059e08cf0d151e8a8e4653014e40a740652069f9a2182d622d5d0b240b2657890cce069d1ad7834421a29193e0ca603329ae082d622d5d1676ce9e0d3c8d3f464f832981a6e0d5f663b065248071afb826c026bd88b41001151e8a8e42980297c10348a760b710ac633d9059e2275044023010430042f081a8338a3399193e0ca6033281ab81a7469e2193c8652464f832981a6e0cce06af9a788623235ad0d7086b6035c81c581c540c664282115a86b5a1ad81b4c12b208c412420c8a30de10ec47760c1c4b320a4a86ea46eba1ad80d720d6b03650363c8f4c12f927c8861e44bda17256f7416259af4cd28655416208f4c48383894cda11c0c8704438321ad80d7206bc03630365c1aee47a60c3208df09dd111c16b504784388238990d6c06bc036501b24121e845e11d7119b16b50b5a45db82ed80b888e06438221c190d6c06b9035e01b181b2e0d77087e333e8623228780c320c6643020621865581a802dc418580b4408db0310a23ad15be15fa181c046010b806218cc08c6688f487d6823c2311914760a0702820cc8d121e8c66446d90ce823c2311966548a3b02880287c18cc890f430202f588a3411e1188c8525428281418121e923818cd0478462321495140e050426250ac63dd1062242d622d5d0b24435a0d5c8d5f464f832981a7e6cca16b48bb705db017110ac47b920b0c0abf197ea69d4146e136e095e016e10a5c4ed62050100610dc086f113f12df187d099e597f04d08200a426c23c4285c2f8c2afcd5a414000bcc18e20ed4b2ca1977a4365199c89b706530194865588400442f93de8200292f910be04311974acaf440d426dc658eb2e5193232a882002188910be0431040d232790ca48caa464f8329819560d5606af81a801774861e42dc23839182e060e0306030780d6c0eda462ba3b1d18ce4bce09ac04d804d7b13a83b0211303d3c50220d6c06b9036501b09923418890d3c06ae63030622464f21949193e0ca60341034b81a6e0d5606af830f90c3c8bff03008315d38020c7e16ad328645eb8110827d6265a080086224bc60ca3431c01ba4025f225ed12be095e02dc21a790d408c9f0655819a41a9c0d560655030f910348837020d0301d18d60c6a048d2087820026f6c097c897b42e48253812bc508e1d7c84d80cc8a3298199c10d919320c96811de86224cc8a6380374819890c06832982ca20681068381a601abe05b858c301a791a7c8a3a464f819441aac19db061f2315d2f98892b3377199146530333821b2325a64b7070e5911a1af0112e41824c6266762904839e16b4b2271091240350d8485ba05bd30478200a11298214100508f08897055d2126008e8842e21d7316b03bf31ff9913900d8228244b899dc2fa808980ab7437a237a90d6c0d6f0360036598f7c11d109d4138608f086f446f521ad81ade06c006cb321c82f50af300bf28aa64228244b80de08559035b241582f502f7c2fcc389d642e86b60360112e823c2385d0e1c86b6035e01b281b0e112e121f089705a30114126144cca08f08e274715a1ad80d7806c006cd04cec228411e162e08525499c0225c0dd4912e33c10bea022602add1bd48dee46b781af01b5e0dbe62070720078301df00f0c0e7f03a001e141c7e0781077d81de51dfc8eba18c80c7a513de3bda08f0844c050fb02f8280027fc165650aa3dd029841676882e025941074078728494201a0c9618eb8ef698ee0b7b4ac3411e11476050e063d21660487c11e1188ca993077bac68c0a4a850818db8319918ce05ea1704a17e50b20059805f502f98121e877a499221244135c05c50c46228b821b2b17e066721879194c0c1e069f85b8823c231ec0a2205100487a1de9091008bb04d70c6a0187c8bfe0270a26ed424836fe0c448d5658bc2327c0a00477e08f08b5a462321410140e0c664975a243d17ce05e805a30225c26488bae05d789a7915748e3646bb06f6827887ba05308107407872403413cc0ef654c98ef782f5262583112140013fe0c574595a093862ba18302dc484906b5c1ab162f08ca6024e114385f50113099f423bd1aac86ac464f832980cca0d07086c90a48228214952420361a23a4243e0c1c187a0e40074003c301df84fc63bfa27d41bc65fbe84d6051b8146009b009af17f90c4e862acb15858a981e281e36c4aa0f720fcb62550798079383cb988dc11e1188c8bea18a28c4a91636058e058f81f4517ae044c09e42157122701bc208f08c4644fd027ec09fc07b242210113017ae09aa589589978200a2d69094204a204a301dd10ed48ebe43b02110808980bd705f50265909a891f60db50b5a46232c46d0bc40bc607eba3e990f308f1e4221011304c60889f451f8c4183604c44062028eaf475b01d390e848e8742210113017d42fe34c610401423c221bc1cde8e5b4723a1c8917d40bd718822630835b036e84d5414889e5c130008984ff20802847846232c1541fbc0fdf077381ee00f9207ca07e503e9d1e3e8799422101130113e86c04360a36190d6c0d6f06bb035ac0d9406d006d5836e80de80e06071381c641af606ce06db0376c0de20e2e03760c22461968a3b050f81440121e8c6642cc02f6c18f48aab4248213310ae0042235530401423c22d69188cb0b545f7017d818cc85c4428302f6c099884aa05cf8174010568c7a42aa21660155c090f4236093684d5a26a912b6309a1851211e116b48c46428281418121e8c665035a2d185552046c0647a2ae90bb225ba0a4ab05d0266213e41eae84a403f82c1d04bd4100508f08b5a462322f6c131e0bda06332171112d405da0415a2add15748a9e05a30424842342d69188c8a3f02910c1580fe0b06704d5a256c60ba0f57583a025e9094804cc45ed82f6818cc85c446438176855d418890ce28ce7464f819500d5c0d5a061f2187918360c1e062ba2ffca44c2d69188c8c8602fb031990b888bdb031c813310ba02aae08028b5a44b3812d0105685c445ed13ef90e78c4685ad2c0b516ec0b7b07d521e451e6c8442022602fa8113ea6304361219380d720e0f177512050bf3040158198b5a842d8ab78360236191b0e9338435b035d80d7805060365036e81c4e06ec03870492c975cc0a14d10852a052ba3f98487a110444fcc085148e09ef03cf21e2108028b5a5344214a814ae081f05bba49885ad2311960140f1703c623c3d3dc812ca083a0113017d4100d02fca2e5c0bd405c44633217600a20131b49a1a1ad80d80848616b48c4657fc83df81e569ee40965041d008980bea0806817e526b68bd602ec031990a207a7e08028b5a5772a14a814ae081f05bbadef85dd839ac1d56077207b703e3c1f8e0fd643f601f490f1c8f2f422109a2108980a3f02910291c2670227e5b20849c028e028a8145c051917c80bd705fa28e6b075583db81f8e2fcb1fad2fb817e52219c1c9e07320737226dd7c3cbef85f862fb94523026dc1fbe0e6f5e910b1603a901db80f682ed85afd04fa03a401d941ed42ed85b0d2fb05f0f04004229038dc0e7c074903a603a980eb4b682080284784433821b810de0438038e01c780e500e570733039bd0e740e76072da4365113e8cce436021b051b0e8ca6035b035bc0d7819910713836d80e1c072248c002f5c975c100112760e3b073d81d980ed00ede03b901dd96d042d695eb82f5f42e1017e80e720759077583dd81f2e0fce03f603f7d1f5490d94e4281995199c8c9f0653019c40d100652069f866440f2284be44bda110817ae04a412dc0256c5ca804cc42dc21fc90a4404b104af9efb97aa8bb7d09f2bd2217760e6a075501dc40f6c0fc6176c2ce397980bd455e9089ef0f432f4e57a4227bc3924bd21148e09ef03cf29a200e88b8825e5aaf3b44db826d81fbc0e6e075703b9c0f7007c907e503f585b443c7e0800af2f179807ba01fbc0e6e075703b9c0f7007c907e52da097018f7e87c787ba07eb4bb7d136e2ee3578c0bc8d5dce2e161787a3e3c5dca1f4a5e3a8f8f178d84b2820e8100d5da52f0f577f2e1687c781f495e021e861cac0e5a4965041d05308100d1712a9a205326bb4a5e168671464f81995784412f912f6ae5417770bbf85d1aaef643e201f411e7e907414c2040354c9c3a5c1d3687444965041d05308100d14c9aeba9746a43651ebc07b1483a0a610201a29930f392ee71774843651ebc2ee50f6307c4177287d0874b83a6d20e8100d4d110fab43e706d0c4d10b6ae1cdc0eae077381ee01f940fd603f8243650cca8c9f0338812f95ca825ee0800862256d5ab9105d748b6a05b5817780bc0062a062b01d500f1c87aa486ca1995199c8c9f0653019c40cec065204bda684891cc100111deae8d440b0205c114e04540240012041d5c8758040381d050e8cae99025f225ed094c04ae025883a190b708bea034f234fd0bf28c9f065302f1c0cb406760675821e88abc19c50ce48c9f0328833a80cf80cb604e7a460810f40c1b04bf99aa82002b8585cc4867143392339d0ce88c9f032881950195606650687032d819dc0d5a068b8b958187c861e5735843650f508f1a460f0307c291284a60de1817180a8c898e429e2100843d423bd0c4484fc03c4a1e99183c1489425301718262412f912f6ae54172b0b96421b287ba03c4a66243d341f980f5099891e3507ae07c310d9820021995199c8c9f065301a201aac0d3f09d8030f90c3c85c902ea016e1149c0a4f0a8d04004477a102408140434043581208120c0734073721ce00e4287265714812f912f684a60257012c40b708e46434f22fa8193e05f9433b02f1ccefc339d33548654060d9b8987a329a200f4207440392010015c2c2e1045270293c0f5c0f8602a32436523e61a220800893e03b203b6c243e923121b30f4703ce03cfc21b28cce4653066443c442d690bd405f9463d217580b984c9208028b5a4293014a814ae0e56074b83b3c1ebc07c407c781f290f98081f05bb84365199c8ca60cc883c5d47f292620ba816e2080285a413440b7285ba286b606b581c643eccadb8509da1b050d8484410507035bc0d7212eb46bd81c281b1e0dfe02f40453808e8858a423704714415c1b000dd006f0089702d695b82311a11b424da08f08b5a4623212385b7086b6036001ba00de00a0f431e017a80bf285d6099222e68154c855808a1047845ad21b280da00e1f104ca243d175c08da044b824d9555205a1186d079243f883bbc0fd20e7707cd83de81fb60eb70cc8a403886cc43650cca8cce4667a327c194c0654033881a200ca40d3f025f225ed4b7005b84f8d945f93ff213c40a340a27028b013c809e809e716c30b5f96ba41ca40e940ece03d801ee51ef6864e04db9f5c873383a9c1dbe07c503f203f2d0fd007ea43e8a26dcfb24100516b4ad22425081288128e0e3e073f03b980ee88eee03b521de10ec48ec74327026dc5a9288bb16ab8b4dc0a4a86ea46eb21ad81ade2cd0437101814270411e1188c8a3b028702878121e86ca46cd21ad80d7806e10715813810c0a319a08f08c46569da28ec0a1c0a1e04dfa1b851b8c86b6035c81b281c4e0e2f49912d370292a26fd22c0375a08f08c4642820281c5a5c09db44ed230b811b448a208f08c464373237391ade06b906cb01c500da4090f46332225d554c2d69188cace31675a170817f40bfb02ff039d81d6c0b7605bd83f7d1f5487f243d223d690c9c09b70d968188559da2cf81682222f810fe13fb451d828183ddab3da08f0acfb445d8239c3ed886c0435b01b280dca4b7627f684e2450304ac86d32720c6d3c10051036087f0228a1b010d6c0dab0372812d84edc1b8539061b8a16b4acdb03a70396c1f568f7e07d3a26dcf73c2d690b80073603ab03f5d0fdc864e04db9f3994cf21490147c0521598b0c7b18af04880443048e959c434ac0d54061415ef0478462321b281c4e2cca5033890f86232389c0e320c66461715878623226dc09b209b607ef039b81cde0eae075783b9c0f7007c903e503f281fac07f047a323d5d0f328f1f55b1a18b018ce06050200ab0050872087f02208226c58c4ac72446d0b22808e886c646c721ad81ade0d6b03680369c0dc40e2e0415a24d9138e8847059b012b10b8a05ec063d2164016ac869c54d4219441a8e2f3a0c4488af023001f69164c091a4334a19a919ac8c9f0328832980d2006ae034e01a500d500c5745ab21670276e0ada456da297c6034afa4581088af0230043150fb4846e0593011d912348588033523efd0ca228e8034e0b56823c21690583a846003ed2b110218aabe90487a11b808ec86ca46cb216200d6c0d6f038b037a80e040e1605a38b1210aa00ab642ae229ec5f7c31e946768551053d8ab68477a2d69092208da024221995199c8c9f0653019580cec0d370329034fc584486b6036001b180e2c04765554216201aee8fbf435e0af100e0c0b5642c8031e9178e05ec04c72aaa82e2410051ad60d7e0415a211d5b84100511deac08424882368090884744332a1b19193e06b60697034dc1ad60d7e0368020ad126c884715b802cd89814100508f0abe90487a11d11b2e846e214b0b5a55cba11100894089708628af0857d2047444638237c1f7eabc4156ea327c1a6e0b5642c80afa846ac86b6119da16e4cbcc10595f3411e10d8cabc91b1d0478556eaace1193e0590032d019d810f42bd714c70243d0d9486b6037081bc15e8c36791b3e86b906bb037181bcc09c748f902aad09480bc7131d0478436021b050d6c0d6f036501b38531c243e11dea8560c4504004200a11e10c4484880487a1b291b2e86b6035c81b180dc206b8023a223b9138e882b446f816240948041607dfa1f69164c2ba005ab2167018ae86ae46afa327c194c067103292b998200234dd1a748c9f06530327819cc081a44af04bc82002100508f0889e436021b050d8486b606b781ae41ad60d7e036501b400d9c0d8f14c70243d092208da049b211d1166c08af045f01180105687da44238adc1164c0b56469ba1a71193e0651064f019a84526206a11de8484480d21995094a0530064f819c40d100546425e214d812b610ba0802847845ad2311955b886b606b581b280da006f407030389c0e320c66463d830b8565c2aa90487a1220088208bb044f21b050d848d6f035c81b380dc40d8f0248211d10b2008c70237020ad082c2b38459b0323d17d605c4430311788200223bd16ac8d37464f832780cca2add440d211142424100508f0844402250225c113629d80862820ad121e841602440ac55118e2af84360a1b091ade06b9037101bc40e140d8f14d00a7688ba4100111de8b5a49d0211d1261a85da06c72174417d60d6f0647a47700d9c0b3607dfa12410b200b56469ba327c193c0caf03328335c1a5406a9040d26ac824242d6955cc8d8e46b781b380de2070a02482a6800b20055445350171117d60c8f459b0ab7520ee2d5a0c4491745501016240fb4aadd464f834dc51562d5a50d423be11de8478436001b181b3606e106ed01bc01bfe070914f90a9f9193e0c9e065f8199419ae0d2a034f0aaf50888044a044b84314121e847442440231c11be04844cf10fbf955da21fc44f411e1188caa9a152921a710ca20cae1554235b90d708d6f035c81b441c540c66555488c90487c17448a8c2369036410010802882b444f2211c08dc0439040d211d1094a08af0230020ed0a601f6a08028b5a46232305c185c0618030c831991f7e8714471528cc91ade06b90248823680da206b80382024d9105685c4459b0211c0b8a046802dc214e457bc100516b48c46433b034dc1a8c2a5246170186018cc87144715235bc0d7206d1035c01c100b8885c503030a95c113c8439043f88cc910568491046d024d9108e0474459b0118016ac87da45930164820348bce22b7040142250225c105690c522f10401423c2311953402a26063321c511c548d6f035c81b440dcc06b8151d21128112e089b0415a243d218a048802482a8080b202d5a0802889e421c821fc4664882b424882368126c8847023a2277d166c08af02300256c16ac87da45930a6d880d411e118f62a1742208226c121e88da05a3024d90da286d246b781ae41adc0dce53ad0478550a08a78487c12201176049042c802cb816acaa02150285055113c840142250a761105692b10e351aa90535a18184e3c23bd082c089e423a21110118e08df07dfa2ce80908901a4333225780a740651032c042a8200a31191b2c8d9746cd235bc0d7206bc037301c680d700e2b0633231ec185c29a014eb02279089408970415a431411dca9d802aa218808f941560155e323e080084014477a18890872087f0415a211c08dc09df423a211d912b608af0230016200fb48fbf54d88a6d810348c9e43292327c194c066906670357c18ae859205ab2246881ec12940a6004bc441da4740339410011a6e8d3a464f83298193c0ce6040d2129425e410011a6e869c464f81944193c0cee08ad881a85ad22e5c2f74311952de0e6f075781f280fe08f4647aba41d0530821cf14bfa14100a4a850e1092298c8220822ec9f7411e10d941f664487a1b05088208bb02cc1130837521bb10d6c0d7606c31f66823c2311918cc8a1e1091a1ad80d941f6646c3235d80dd8052545038243d112e08da40d70401423c22d6950a8852602950295814ae052c072b01cb01d2e0e9a076783d780f880f8f03e60207c08220b7702df03ced0f9c8f4f51fc819381e2ea8d5148b8a49c527c29440292a281c121e8897046d081ad0d6c06f006ff89044a0ac1ba90dd886b606bb0389c1c364bae18ce05040292a1ba91bac86ec435b035bc1aec06f107170386c154ca07502fca1640482a8bdf05f502cd845568b56460b941a823c228ec0a1c090f4220815510de086f146f321ad81ade0d76071381c300e30207525d706ca46cd21ad80d7806c006d301b840dd406f0070b81c401c5604ac09eba2a990bf292eb421c816400b2c0bdf05f50319c0a08060503e023ca90a4a9979427022758115e062142c401f0908a08444147402d590d38a8dd43288349c1a8e0bce42e302e3856f423bd0c44859c059d0315d0d5c86b1464f832ac0cd20668342d0d37434e2327c0ca2067806770134912de263a0c448c4645e3817a8511286ca46cb236690d6c0d6f035e01ba80de00dff036b01b981bd4071a07158319918f60be7050f030b8191e8ab74292a2cd80888044c0795212d813b689df426f0231c481e07c0503882a9d087228a7489d21648092c917618af08ef431122d591a6e869c469d2327c0ca20ca603328335c0cf0069e0357019a819dc0d6603450125818ae898e4242218e112de04a6048d22b5c09a4937b42e90546823c2311950ce05f8143aa1ad80dd4052545038243d112e0ab746f521bd91ade0d76038a038d818cc8c2e4d3d0c46437a0389c0e320ab7463321130185c22ab534f01104a8d4199419ae0496090904784623228ec0a1c0a1e0487a319911760e27435b036980dc219794256026fd09d4062024f1059c059d110993ff896d0080284785413a22ac08ac08ae020701d710e8a8e8e501f0a0f50bd00bb605ad282750b888a1e06170381d23ea13ba4bbc2838103321410176e81ca16b485b905f3018600bf28e17438621ad81ade0dae03728369c0dc4212a0277212b0147626fe16b4a81942f407ba01eb687a54992275850bb00bae050f05619140e21242a3b047845ad231193dd00f5b43d2a82e020e812ca0975a18b00a081d614ac3218201736050e063d21660121e86ca435b01b000dc209c7445f1f6c83271b42820029bcd0a4c0a4e0527814a416de072a072b83a580e98076803d703d7c1f0c0f8703e303e380f928f9607cb8101416be07be44db89e104fc4a0f94d110f1653e809f191b3486bc0715840344fa80f9b436527d150d6c0be6070b85f9864b063781efea62a1e7506c0435b0389c201a203e07cda325831bc0f7f53498f3a82a321a210d12868a468ba327c0ca20ca60655819940cf006ae065f019a819dc0d270683819d0225a04be44bda3ce912b620f90477a11e10c44a796044fa10e40882090f42488121113fe0a3a428404c800f288a1704cd8315d098c8b2a031a024690ad8047108b908ef423c211100898089703ca2243d095c048807a72121113d60a16051d2261809a28bdf096505f985eb817a80bd00f1649f489cc90888044c044b81e514ea88b5a4311231191b2c8d9746cd235bc0d7206bc038d01c101c5605c448068319918f60bb602a329d451f36868843452345913fe0c96064f832980ca806ae0683834e81ab40c57451d230f918d40508333704784487a122011de862242a321a210d148d16468ba327c194c06540655819940cf006ae0683835680ce804844896812f9142c0a3a42800261818ae84d1463d818f8413a861e05db0f9b85ad21889188ca6f413888227d0d8086b6037a038181c4e05c44633280f818f60baf07cda151915748c96034421a291a2c8b36064f832980ca806ae069d0356818ae8b5646350c3e823c210e40882090f4248823bd08e21ee807cda325831bc0546434421a251a2c8c9f0328819500cca0cbe03350353c1ab40484461f227fc08b80c074595091a896286ca83112997516d60bbb05df017800c540c56039a039ac0ea80eab03b903db81f1e0fc707eb21fb00b5c07d244db883e44d10078e4f740100516b48c4647eda32580f42a69442f5017a0264893e9109121b010d8286b606b7835ac0d9406f4071381c640d9c0c6645d702ebc4d3c26bd443f81544cbdc10054d6a082b422502ae9156e8b46054fa356823c210584d580aba455ba2d18153e090f42308490823c21110089808970797a243d4d328461064f812411a6e05900ffc22cd85ab411e114760a070647a2d18487c1001193c0678040d22578268498a934541b010d828d87435b035bc0d780e27071701c3931341f6108e2596e16b48bd7022107ba04cf22630444fa2f9817d406c04360a4c910d6c0d6f05cd9aa085ad21130112e266802fca2f980ab0132445cd02e6c0aa886f046f3a1ad80d780dae036e1313823c2385d0e1886b606b781b281b5c0db60487a13040a0a265e11de86225325a13e813ec09f7039401d240ec8076607af01ed00f6c07b847bb026dc34221ee81ef504004477a97e5102c0452024081c701cf60748074b81d481d540eae43ac01d64100e080e074da26dc41f21ee8075ba325832ec0e9e531687448c701ba485eb8110827b617e64c48132442f4082e013de12ca083a04bad0a084ee20c448c4642e882f984c02074144f78839c2594107402dc252240bf2869e469f234fd12f685ea064f81944194c1bab063321a141aac0d0f06af831ec14cc0c3e430f2315d0a8c99bb4577053c85eb81108140c05f9438724fdd0d78044a249b25b1464b028ac145e25ea458b039981d4c0ede07b501f101f8c0fca47e7096f43f4c67984bac85fa039d01d680eec0f7703e603f3c1fb40fde52de87f1836d236d90d6c0d6f070301c303dde8be60bf3112d48de0473c0d5c8d5f43582327c194c0654066d81a201a7e04be44bda96f110ce0e37071d8393c1cac07320735039b90e720e7744db9ee88cc8896e00b709f1b129f168b08010401420902098408a1cf21e7607623dd10401423c22d694964882a049d812840944094604a3838ec1c7c0e7e076703b781dbe0ee603ba21dd81ddc081e0208016f016fc076a44db892f90c9c257e075f22f5c08840996436d236d90db886b606b781af00d940e27036081c301bce12eb444fa17e5112e05580487a166055546645194c0cce066b033681a0e0d36069d0357c1ace24fd456701d8911de84784311213e04a5086b6036001b180dc2253c05ab22cd84a2404844244027fc1474850803208315d18ce254b0487a225c113e8439048d222bc09c48bfe089aa2f1c26400760431007f9411d688da1d8f0c4646cb236691ade06bc06dd81c681c560c6645f386604191e8760461707f94763c23bd08f08622462322c980b240484462ba1244422e0c7b051d227f809c089bf4302831991c5686bc06cd102a8477a1b281c4e251e05ab22c984a1c848444ff0845c51d423bd0c448b36128901211091009ff051d2190418ae8b3f4633a4de83112845c167c147e147508ef423c21889188c8b2602c90919109088c574535a124418f606ee4487a31990d720e2f40eb0ed7527202d590b200762427c030380b120460027121b850dc486e4435b035bc0d7806ca06f78389c1b1c0dfa126ea23ad0ae2857c0acd0b361261a1ad80d940e27126e876282ba24bd823c2311909f00c0e02c48118009c486e246e3235bc0d720d8e06eb01c441c5e08eb4310a931c0a4a91d40322881d8487c28ec0a080a07090e24bd837081d8909f00c0e023004e28df58778823c231190d940dde037a0389c121e853e06332225c17ce2aea08028b5a51f6a14a814ac0a570296039580e580e9a076781ec00f8807c503e401f290f980f9a040f82ddc0b7c0f7e44db890410c9c24861e770bd70221015510de086f143792379d0d6c0d6f035c81af01c4e070c036a01b7025d6895a028304cc827c08fe41e2e999146530333819ac0cda0675833bc1a0e0d36069d0357c1ace241245670311948782452435b01b280de80e27123202d59166c133242ad2113017ce0f2a46332319d1bac23bd08f08622462321640164c059202422315d09220c7b0487a3199088205ea103aa2aad24181c6211de84784311231190dd406f00292a14201474850004ff8315d09088c7b024882cf816ac85900553a2a99088205ea245104004477a18890b4809fe0503814101474a117024222c9816ac8b3603208315d167ea29a120aa1ad80de00dff0a0aa1664178e0aa7489aa10e4098c891a44bfa2b5c333a8671433a2327c19560c9e068b871f440d411e10d94133b266507c04230240f8df587ce8327030380b120572437d237d90df88dfa435b035bc1aec06bc06df836380e220daa0372023ad0c4284ac02712275c4ddc2f5c08840554437821bc51bce86b606b781af01b5c06c1036e212a908903f781fbe0e6e073783abc1dce07b907e503f2c1fae0fa7514ea1490147c0521052301364136c0799478fa3d1933228ca606670335819de0d07069b034e81abe0d6711ca01f69333a86714339219d1193e06510655832780d0c0d1711d7a1640477807f0423023bb8ded9bc185ad21624181c23b41096a2eb822dc188616b48a6705cd82b9d27da271e11de862245ab28dd5188e0500051d2822d12560b3f51cda129408740987448d22639133612fc45e5014e509d410011034853a02a322999171c05c8226b0ace10e6a6675332299d70338a19c90ce88ca6064f8194419560cda033d034e8193c0690034f032b81a4e0d1711a62171414be04a602a328dc816aca375513004edcf904188918ae8b3e3e8504004477a18890b200b2602c90121118ae8491063d88d901034844502141c9386232105846640c66430288d590d6c06c00cbca22bc218a883b4225010e444f4100508f08d6b0365020ad121e844a0220822ec2a86227a080088ef431128c8d0b7085a505930164812be0484462ba845c0be004d24a0ca1114174e85ca08f08b5a438b031e90bd805c44cbca1c111176488a080284784713a38a91c5686b6035c81af00d8006b806cd020ad121e844a0220889e85ab2100108028b5a430e08c0445ba8e27471521ad80d720d7a035c01c10333a8671433a2327c19560c9e034f0345c103485b84423829d80ba2082b42a32171110fe08be052d025584234100108040530025281001333a99914338a19c90ce88ca6064f8194419560cbb066b033bc0cf40690034f0349c1a9e0d170d6108a680b70854649db8257c0ba4056c456d21349365e04190513098e8200223bd16b48c4642d20667533228671433a23298193e0cab066b03278195e069e068b820690b70884704af0174414ec1c1402a3212113e848a5a0244027fc18ce1fe5063323d5d185c22a902e221818455686b6037081bc01bfe059905cb82e6c155689c7421c822bc48d436ac096c547608f08e074382235bc0d7206d603730365c096c090f446d09df844b889e90eea1744452487d211de8b56459d016700908915f045b010e848d4100111dea1cd5111a297c43be222c0d968721409f21074112a219c50ce48ce6433a2327c0ca20ca60655832780cca0cd7068701a400d5c0cbe06938341c1a740d1702a3289741034853c420b0898039c0859005930121109222117051d227f81e8ca1240200a35ac3ec455260b240b5645751f208200210080a740fbf49db81620185e148c45ff062182002311912f684be44ad81290129c04a607a323c7d140c0442026622f6c18cc8c7b05f5888e0103484b004af03d5d0f328a1e022601495135691f60dd504004311232790ca48c9f065301a201abe0546462ba10a40b24736608009469025f27c50129c081a4f888327939b260aa188c85b8434f234f91a7e9c85027c8327c0ca20ca6083a0336c0ce206820344034981a6e066c03400343c199c0d5f025f212904412a1cf441122071e8d04c242c104004311231191e3e894f42210281808040837041d013310a8c8bdb029e2319918f60c5742c906a9c5ab42d690fb49b2d10f586f040fe084f902c48877d0f14311943ca07f0427c841d0439e879237d0100216b4858905d701885181c3d1a188c8a47439921c945238874816b48c464f72041d00b8885c50de08873c3f84311920e821cd464d0325c633486cc3f843268192e107418cd21c545ad27b90172e171216b4a1ae03f8286cc378285c50ded8839c0b8884be478fa381909480f464221028180d6c06da0999178c4261052082f6c94792cb7047845ad213e420e81ee402e22171442868f46430307214428a0f1f4cc8a3298199c0cda03408341c1a740d5f10b02848d0d6c06ca06df87d990d828d8646b7835d80dc406ec10b6a19c5193e0cf6033e0137042e621810292a271d09c088bb27cb0478451d8281c0a08090f444b881ad118e08da046d83d5d1f7e84b1061304e885cd8b5a840d214c02a34149509c289d613770c464cce866240f328f57450d8149513fc0504051d23199422e0c7b1435062242dc21a791a7c8c9f0328819c40ce0097b4cce8662412b6079944b323d5d08980a1b0efd82d59263686b603750149513fc0a3a508b8190450d41108140c849a0fb48589109e8f468415a1b09234e440208c0198009649f6682dc21a791a7c8c9f0328819c40d0a06880338025ed333a19890da9896685ad217112642177208840a0604cba4f6044fc12a426641b290d6c06c00228a21fcfb6423bd09140b26028099f4870321c190d6c06bc03601edc8477a24980928092b0e498b568200223bd416c84090433810d010d60906071b8393c0e640e6a039c01ce4100c0e5a44db87ba107ec2f7c17d404d11c8d0e774cbb01cb941f08a4720eb20e645e382f5c0bd0072149922174441ce05b8434f2327c0cec0d4e06ab01319187c8500180f1bdb339920d8072322fa8089805f9470ba1c390d6c06bc06c38227d10fe04420220934f84cd01c91419c8be602fca385d0e1c86b6035e0361cfb3418894174207242e2863803748097b425f2257c0b70869e464f8336c1a9c0d5604a7a30f9180e8c47028019cb828204ee10e2c9c831c5d08ef431128281162c0b1702c6039981d4c0edb07b503f181f9c0b5644db834e9194c0ce60356012f93dd007e94cfd946e8f6da1938136e815616b48c4642f4017a890b411e10d940dbf03728243d13744ef211de869e469fa327c194c0d370667069745ab423bd3322999d46531f4a8477a1a791a7e8c9f065301a08199c42920c4485000ceb8c57823c23119140e05040487a3199168c459618cc85ea03028166063d44fa4a15c11e1188c85a4048f818f02ccc2d1849b431190da00e27049b22d18633481743dde85f945db8381927d286b6030281b84270c2d691c2e870c435b035bc1c0c06e20a0485c48200a11e1408a203d4455811580eac0eb605db013e416b48bb702e2238190d6c06c608e90401423c221b810de0736073b0227d176c7d223dd81f390fae080dc0fa20faa3dd10401423c22d69188c9f6442fd02fe817f605fe062f02dd816f60c5a062d87ca5365a04f9056701885259405880fe32206c10fe0451436021b050d848d86435b035bc0d720d76036281b281b560dae06dd01b941bbc06f40380835ec0d9c0da706db01b880de2070006c781bb00a7c1ff642260225c096c090f445d011d108e089db451d813843d2417e0153e156a08f085a40fed01664121e9fe20292a27f83fd28bea04d524d0d099017e61e6c84b604ed83d690a1204ae08de097b8200a11e1125e049a023a22ae9084205f8241f047842d20121411740b47023a22ae9156c847045f5017e0098204b604eda28ec09c2049044cb8255c0a9c211a08029f6c436021b050d848d86435b035bc0d720d7606b581b280da006e9037a01c040d880da703710376c0de2070006c781bb010568a6b022507df83f468bea02fca41f817ae04744fcd934f823c23cd93f2684850fcd2144908dc0474445d87a4823c2149523a4048e0555a11d10bf041fa08f085a402cc8243d15568491023602f5c08e8879142560231933229f424270232980b240a3b069d02d59166c24da11de8478421c81108088207914487a66450922046c0653011d1199c0cd604578121113fe0b2612350401423c244b808a0844a044b909b86b581b28cf642ed8176e7d86089420ae16b485c44f98a381910fe547e080284784623227e813f607b2427c814950dd486ec435b035d81ad60d860228211450894087f10570cce085191bc836021ad81c0c7bbe1b2e86b903821eef8477a1889332299d706530315d199c0d07050b987685ad231190bc205e20318018c40bf284f92595040145ad217113e3e0e064415a1ad808944b1216b48c4645fd02fec1f548fb7427c86cb40b1218860c0415b216b48d77435e01c18f774100119ce0d1604bda12f91754083a0a8d097b425f21728d02c100111de881a464f219410ca48c9f0328832980cc4067103440343c199c08e64239212f9122c05ca02422151908ca14f216b48c4645fd817f81e6c8f5a42260286c264089ee04eda2f5c98cc2d69176e171214364d0e0eca076e03b883bac16b48bb605db817111c0c8704438321ad80d7206bc03600365c1aee67ce080086224f5b224f81dd404040407816c016ce121f4777a19c50ce48ce64673a19d132ec0c9f0328832980ca80cab068701ab80d0c0d3a06ad0345c14cc0c3e430f215190a788c1a05770315d18d42d5a36ee1beb07d5a3dec0e78075c03f501fb80fe409b70eb9079283d069ea7097a9e9d84ad8257809600f3747ada2fa808980a1b04d5a4b146dd42d690c44869e035101ab80b7085d10259029d812f68ce64653034e816ac87a544f786d0c20e812ca099222e5c0bf292eb45ef8319c22022eae08009e5e040d2792c097c867146732327c194c065c033c01a780d5c0d3a02dc22d590ba21ac20f308465c16b486224da1841d02594132445cb817e525d68bdf05f50319c1e6e917718af095b04af812c4f294327919548c9f0655819c40d40097b42dc2256c12be04b102e883cdd1eb684f6050d86d0c264085e8264904a43c2d05a50eea212903c181e3749cca78580800881a464f2327c0cc40671034281a2011cc897b45d506a842a3410013c2c081a464f219410ca48caa464f81944194c0cab033881a140d100cba0330019b01a560cce06af81a8012f685b845d50257c096205d402a32223814cc9c934567815e046b41005082c04a503c921e95140c135349a8a1b69089447e2080084020efda327c193c069e02dc212c812f68672433a2194419560686068b84ca90b2477aa08008671034281a2012f684b204278109836a685b8469f234fd0ca20ca60336033381abe724e11de8622464f019940cf0067c034f01ab80b708c574259031ec12f68672433a2194419560686068b84ca9164c1db8090904004477a18893b528402025f219c50ce48674464f8194419560c9e0332819e00cf8069e035701a181a2e05b84995212c8164c059202422315d18f6050c0ed6076c509ec0f5b430881198274c2d69368612ca0eb0a2e5c2fcc2f7c17d41b181e6f04004477a1889097c86714339233990ce88c9f03288329819560c9e0332833a80d3c06ae0657033b81a5e0d4706838345c103485b84ec0a31bc16540636051d212110a100a1604bf81e95342409ef03c926d0c140c561a11de8bce0ebba14c01656848c0d68028e90f2485083a2b05464eac82e9c0ba416ce1657062245ad81714391604be4338a19d1193e0cab03570345c39881d3d4eab0315d18f611970623241d036860c6642f504b280bf28be6264908ef448b0245c41dc319c3a8e84a4025301e490f4a8bd7050304d4d0db48db6435b035bc1c4e070c25d70400425f219c50ce48c9f0328832780d42081a42989c4c8200223bd39fa9d11464f832780cca0d0e040d225380a6204be42a3219c919cc853c43288329819dc06a10683834e816ac8b3a024221404147485080e8c217180f4a89ef0da185619140c0792421d098e85cb22f280f24844203d2a27bc140c546a08008671069b81ac8097c8b5642e481728094c094e05c78151910349135031c2194120128651059d0343c29e410010c449cea464f819c41a6e04be45ab21728129c0546440d219410ca4865106530343c1abe10810a7904004311232780d5c081a462ba25380a6204be4e65854683112297c0a8c9cd9025f219c539964342080085c904a702069193c8650464f819441a4c0d370687815b116ac8aea0a79067146732327c194c0d0e069d0501c29e410010c449bfb04bda19c50ce48ce64673a327c0ca20ca6032a032bc0cb80cbf03328335c19d40678033e01a401a540699035481ab819dc0d27069781a841acc0d07069d0331c39161c8d452f815190850053a0427044d039260b5642b6218080f4a8c5744f786d0ce34c23bd0c4485a505930164823ac12120fb88ac738fd04a4025301e490f4a8a0609a9a1b691b6c86b606b7835ac0d9406c133d9119738f9053a0a8d04004477a1889389205464214014e8109c10740da18717816ac9c69062ba2cfd12560a3a4635831b85cb4188918fc06400320828e909a404e904ff03cdd1eb68a1b2b0d08ef43112311938980c574595a31ec091809170633228e90a100a170ac3225fc0a0c050404c387888311231a80c6c2e5a11de8622452d029f80b900b8e0e08870ad0b4a05780e1c231bc16540a3a424221250124c10aa11de8622462ba2cad08f2048c048b028e911cc050a050b811a8111e10aa11de8622462322d5938280484489a8315d210a0c7b032081f85147489fe04ff81e490f4a9074023002c3c17ae1b4309dd8c668477a24a8124e10aa11de86224e042169418fc0c574613a18e1167448ca0c448b564e00a311c184e8614446785798477a188918ae8b2b463f8123051d4256c12bc04b0079ba3d6d17d4044c050d826ad1b748dbb435b035bc0d800d6e06cb19ec8200265d837829bc30ded812f912f685c904a7030f91aac8d5a464f81950193c0d162d1308ef4311219c50ce48ce64673a327c0ca20ca6032a01ab81a5e0d07069d03568187c861e45ff8315d18fc0c7f05ab228e909182cae0b9405c8290118e00dd2025ed37561bb8425906d4d0b7093030d0b04004dc782069193c8caa464f832ac0d0a0d560350029980c3c94580b710688468b2327c0ca8069e06ad051242dc423bd0c44867146732339d29128c9f0653019502c9c8699068383568188e0c3e4cdc031ac18d40a3a45ab224ac59fc6e20097c8ce74a44a19500ba80d5a0c3d0400441d01519175405b8434f234f9193e065106a7035581a1e0c3e430f214f1180e8aee3377062242fd01ce80eb40f7707e783f6816bc05b2062701fc50fa8948909d8265d8136e04be44bda35591aae8d5a42520327c0ca20654064f033a80cf006a50343034580be21b5307a3a27bc20ea6d4208008402021492fd820022069284284a504bf03d1d140c158649a8a14200888044c0268879a83f503dec0e78075c03f701fc883ac3dec0e78075c03f501fb80fe4056220eb153242c88296c21001a720ce20688358d09cf0e8d0622431a0c06838821c490d6c06b906b581b280d8467b20b3c14f22a6490c935570400461f2522412f68d5a4214819501a2c2a3a0be2134a14dc0b370af1044509a5051a0515828bc225a91bc03572357d193e0ca60344034fcd63443a436128530151f04004d2e06bec10349afe464f81a78151c8a8f453b0297c2dc419c40d0a0d3734e10c9e43292327c194c0d3706af816b134e42d5e35da12af0d2e06b700b708a5f151f1ae64332a3339193e0ca60344034fcd6f46b7035bc868843452327c194c06ae069d1ad68957868b8547c1a791a7e8c9f0653034dc1abe05ac45aba23bd0c44859c059d111e8477a245c0918263a193c8caa464f832ac0ce2068803500680012f68a8e45d505b88477a24a8223410011a6e8d3a464f83298193c0ce6034502a3d354c04be441d081a8d47a4c14d0fc14e8167408ce057ba1259085484e50c290a5b33f10479088d0b5a42e80a6b85750ada8200233980d14097b42148a8e82b50a6686d7036d8989c10010cca8cce464f832980ce206880329025ed2d102a3a080084f40547a20e825f41424cf0c69d425781a8a4332a6a1cd2e469e1350686ae452f0327c0d102a3e267467de08009a7843572357d193e0ca6033881a140d1006520d38081a8477a1889225a49b21a7e9275465311de8477a43743114100111de86224547a2a3914ec042904bda12f10a3405ca05aba16b10b708d3f493a8329814cc8d5f21bb0b3e090904004332a3339193e0ca6033881a200ca40d3f040d22a3d151c8a7602149a148200268b4343e1a3e0d23068e90cca9a43199d040043572357d193e0ca60344019482c4c206a346c1a3a4357268d06afc44b40b58912d08910b578332a3339193e0ca60344034fc151e92ff029885b88200234dd1a748c9f0653032780d3c068a0547a2a3925fe053802dc214c440d423bd0c448b1702c605aa820021068106c04be497b8a8f848d0484835b06d082dc2172825e412942624325814748d074653033980d5819fc097d0400454722a3d085205301035040042148213c0a8c93aa08e506710344012f90b942a3e28ae85c9187d05c9097d06c911d705910ad9128d0b71097b497b8a8e86030ade8200a11e108a2845042250225c220a20ae0802847848970114508a09621121f07700775046f0910c327c33e42ce824b412b84cfc4440487c100111de8434043584c68311234181aae18ba147506ae46afa327c194c0671069f8664512f684be47232257c8a8c129825f4100111de8622421a021ac1c8c99aa04bda12f912be04a602dc21a79193e067606ab199f8311231a817fe510a0c4486714673a327c0ca8069e03570356818ae8c3e430f22ffc0c1c16e2180e30fa0c44867143392339d193e0651032a01ab819dc0d5a062ba13190c6830fa097c84a6332f0b56430f22cd8182e323e080084be44bda129412be095e330506520673034fc097c84a632fd0b5a42fca2e5c5ef41001097c897b425281298096204b00a3e05b882fa09a7835b01b18477451f42dc435ac0de8082b42250ab786d301b840958271e080086224bc821308290417960ca7a1278127e0e3a0202048850ce2867246732339d193e06510653019500d5c0cb606770351c1a0e0d3a06ad01879187c8600062ba31fc18fc0a3a45ab227fc0b220bce043d04c58200223bd31bc88170229023fc0e380e7b03a403a5c0ea40eaa03ac8201c101c047a047d0638032101920464f81a780b70965604bda1d1112b605d402588257c0c3c8746474321ab113d604da050d832981a0e0a3a44ff02fa82a0286b602b101ba820ea14960c448671034101a201aac097b451d21879187c850002ea016e12cd08d3e469fa15a40ca20ca606878357c18ae8c1a063f057485abc1889144c18f8464f819c41aac097b430f230f90ba80c7f0300016e118ae8d3f46530d5f8311233a819fe069e02dc2595812f685d402588257c0c3c897f050d2355d188e0641032882d59196c0cee06a381644179c087a098d0d374a290d3a820021889301a852605270293c0a52072a072b81d300ed00f5f07c383e381f2e0405020402d9830228bfe030003ce9308c18750c4621420144c18b905ab234dd1a748c9f065301ab80d580c57463f861e8477a18890c820c574357235790d628c9f0328832ac0ce206760693034dc1aac06700334012f912f68ada42d621879090884a404ad81394115e0489055d8305c09100f4e44b32547513d6099b035b013190dc20e1705e38271d136e1074028212eb8311261f416ac9883030f231f818ae915f08e106ae86ab21ab1193e0ca6095aa341c8acc23bd1a6e8d3b464f832ac0cca068408ac84848477a188908f2184b0c28a327c19be0678035704ad418ae8b56434e234e91a7686510653032ac197c0d270663033980d580684056d212f912f6861e451d222dd0c7c0c1b04c3011c912cc849209a3065e0693034dc15b48b5648a108b78477a18891256050c08df0b56831121640164c059103df260f818ae982a0d5d08ef4311231ec3020061e463f818f818360f4e44f5860c40908982a0ccb04910c1704be04bdc60b025f012fa09481827464f81a202a3445ec3714337c0cf009664c0f828e91a0e8ca60345054684ff0261809a2844404db82b18188c95494a9a841d00d6c0c66438b017a863d430f91ab48654068b05468200223bd0c4497b64b2b012f912f6965142520129412b60baa02ea012c4174c095f02590219c0868086b071b838ec1c9e0e560399039a80e7208f6047d81c990e48861e4723227ac1aac8d574356235691ab684da050d8327c0ca20ca6032a032ac197e0cff035701ad019dc0d470683834e81a2c06640be305f31188e17ce42c882f382ef4131a16ac859c2f910622462ba28680a0028ea11ae0472280b062245ff0180018ae97b705ab216b10c820abb051d227f817d41501435b054d4945415a42a34100111de86224a44816e112f6869e469f234fd193e06510653019881aac0670033c8357c0c3c8c3e4b342180015ac0c574473031fc0c7c0c1b0a75221a810d604060268896682db02db80e70075802d9050fca7545c042f18873803ac16ee8200223bd2eee88a604550201c2e848d5746ad219440ca8066e06938339c097c974302b7217284a7c2a39144c05a50c8504004477a18892e80840a04030101811ec174246ab2355d0d588d5a46ada327c0ca20ca6032a032ac19be0690034f01ab8197c066e033f0349c1a0e0d3a067381990097c897b4ba185d350b240c574ba20140814748a170285096685ab25d100b7085ca056f215b1116e856442bb047285ad894f8300894f861f21804b5dc5b1c2e708c9f03388355812f6861e42ea16788311232780cca0690034f01ab82e24172e061f25c0c967c10011aae86ac46ad21944194c06540693834e819ce0d1605ab212f912f6971a040d212c8085205b842e50546820021889106e083a056d22b790ac88600210308ef431122c980b240484462ba14302e068d57435621944194c067e06838140851d418790c1859e20c448eea0910a19c50ce48ce64673a327c0ca20ca6032a01ab80cfc0d07069d035680c3c8c3e4300169f820025b1c2d3285b20b2b012f912f685d4025902e980c3c8d5646aba1ab1193e06510653032780cca069003570349c1a74081a441b820e82d9c0b56456d22b790ac88600281508ef459301648275a0484489521430a0cc10011f2c040505af85aed1aae8d5a4328819500cdc0ce704a784be831121879187c86000b550253c097c8671433923399193e0651065301ab80cfc0d07069d169f83112336d0cdc8cde464f81944194c06ae068301a7019fc0c57463f831f814748b5645930502820025a1c2cf08d5646ad2327c0ca80c9e034f0339c1a2c05b8425f225ed0b94094e02a3210a440d4188917ec05fc05af04ec129120d57425f219440cdc0d2704a7a1001106e083a0add08ef4311230f92cd08601030002c980b70869e469fa327c194c0cfb0341033381abe48da0c44861e461f218040c0005b8434f234fd193e0ca6069b8357c22022d5a0984164542d8816c82ca28ce74b27219500c000d5a187d097b4a3ea175094b418890ce28ce7464f819500d5c0d5a062ba183030f4188929d485b405dd81778177c0bbf02f0039ac1d56077207b703e3c1f8e0fd643f601e8513de1575464f832780cca0cd7033c033d80cf80d0e026e026dc2c468abb2c4b0538151d0ac60b0e07d2883a04034b0fc21fc089020ae2c3607d2455f8296c86a457410a100a3b0af72584912bc04b00797a286c3d54100111de881a4252814c02b5604be4242219c919cc8ce7433a212440ca20ca6032a032ac19dc0d3a06ad0345c098a861e42a322a3d08720abe029e22bb815de0b56424b216400888089f498515498200223bd12f6899f06732339d0ce88f2f46530195019560a1b0683834e81ab40d1703d5228e90c3c84e644ff8307c0908846604938206916ae8530055f014f02a34100511de847846232561913fc0a070282031992b4c86b60360056d4090884910487a365d0d7206b80228a114110fe04440415a11241e5e8a1609a304004ad5820692b52097b43392194419dc04c6421c84518252810e8abc425781e5e844c08a104004200a23bd08f08d6b036501c64121e8491024222c982b2204be44bda12941034884704af020ad1e5e887f26870ce64673a32980ca80d3a06ad02d590c3c8b36060b82f9c647c100508f0951a499c014950882087f037521ad81ad606ca0415a243d08901142097c84c548ac06728200219c40cec06820344034dc1aac04be44bda1879187c84a402528256c182e0bfe0a86020690ca086524328832980ce006790667023bd136e153203e922b182a6a15304284028ec147489ff0242212442a828444049502d590b2012c5023c21b28121e8450445d811040920916f0d830478426883cbd17d4044c09170243d1176044104e3a227d260c1b8a201a94ff48390e2782c882afc2d6423bd2a260f2f425701ea92a3204d1451302858098c8484421c81220122e05ac455d854750d6c06c008a304784365040b49d044ce0228c1110099c0a3a44ff0158026701142133409664272828e913fc0bea094595018200210a412bc04b00797a1ea909b40a1b02a32296c29e81f4a1b5c0dba241504014291040351c4e8e2a435b01ae40dc206b804e3a22f8415c11e1151c8abb022602fa82632134349170277d088240b6080088ef431125224097c897b42528256c29888c9f0341034dc1aac13b0030f230f90b708600069f234fd0d4086510653032ac0cd80cce06af832a818ae881a463f831f8109e0426051d22d59092c048c090904004200a1889193c0d2a034c81a781034937b02dc2211c0852084f04af012c017ec0bf702fe01ce80eb4077607bb83f68189c0fde49d821e690f588af603562356909b40a1b0653019501a740d160a4981f51151c8abb05f5011301356934346dda21fc1ade0d6e105708ef42c8816b116ac940542af011e459fc15b10adc8b26116f06714673a327c0ca8069e06ad04ec02dc41804094c0c3e49ee04be82800c578a310400835022069195632aa28968c9f064f0199424808cc743322195019560ce706ad944c8477a1889162e058c0a2f07e98338a339d193e0654064f01994198e4902097c897b4252812c840d4512116ac8d3a4653033980d585132174e151a1ed607ba08ab21a091a0e8c9f065301a7819cc06ac02dc251244bdc355825d285d40c3d08ef431122c5c0b1807e203f302d590b7093031a6f1433464f819881aac13b002dc234fd0d408ca606558333819544902193c0665034f049010b70866449d8232ac6adc4ea05ad44ad45ab41001094804a504e3a206917fc508a10349295187d040042db01ce00f2093b04252847006ab441dc0c4486ae035a0190862bc11e10b480aa642aa224782ccc329832941001149e052903d703e18842c167089541818270c2fa826a416705ab42878633435591aae8c9f032881a40197c0d2709db822dc56dc2fa84d542d69188c8bfa02ff04e18200a385d0e1886b606b7835ac1b6c139b105704aa0999059809210dfa435e06e486db235bc9e4c2d69188c8be705f3121689ee89bb83560c3e8477a1889120e08f7031313d38218881a8287090f88650ce7844fa1c390d78361e0898130608028b5a42950295c2aa445591a0c86844328832ac1a5e0d3b059585ac823c212189e2c1b04228c2b1808842aaa0884265e080284784437010e0121c0e7604cba403521501b6a11b413ba0b2c06090909915a82cb115a8311217f02b2416b116ae929d095f2327c9344188917ec0bf718770b2602c912b58593103d868b21950663c17111c0c8704435b01ae41c2e0e2a080685f986df81b9413be84f044f589ba82540221c2664100111de85b8434f234f91a7e86a0464f81944194c0cab033101a140d100d0f0667032a811cc8472492004d31157e0abe0980815190850081a429e2116008ca12121f1e07cc0b710b5a470ba1c310d6c0d6f06df838180dc405c4425481828912c2afc26c4133a434421a291a2c8c9f0653019500cca0d3a0663934a864f21949193e0ca60667134c85eb82fa82fcc2d691f4c0f7e07d5017110ac40bea02f485f9822102f5c2664110817ae4c2608f086ca090493498331034dc25c016b208028d6b06d7036e8105684c023910bea02260227d0d8086b606d7036e8098026aa112e243e08008abf252306c046c321ad81aec0e270376130e8200a2d690de80e0602e22295814ae0562156d0400440d229d8151c8546455f8a6685ad22ee90b8891db1c1d0562022602fa80bf2924113570dae06dd11e18373237391ade06b906d781b788f0c13044cb4243d18cc861602d10c8f8806852586d581b94096c277e0d6c1b020998889f46db235bc360c34dd25788c9f0d3d0b2b16ad0400420e0a66855f029bc547429982a341001106e041c04bd215190ce88cab1a2f097b464f867186232389c0e32100d063322f9c0b400a1e191f0c46480691da82002198819b606710473225ed12f48837026c094f88938b5786ab24b0c3564243d0a1c13ba0c44859102d6234dd1a748c9f065301ab80d58061e461f218300c00315e08ec9174205b0b37053b85788832905f83612469c47742ae90de886b603600450864f832981a7405ac45aba1650164e4ad608008d37469d2327c194c0c9e034512938477a18890cca06ae21b70d6f1add0a5b151f0539151d0622434f234fd193e0ca6069b8357c950418890d10868a464f832980d5c0d3a02d622d5d164e42060b58910f16af125a0c450400453b02e9c1034861e464f2327c6ab44a340b708a8e4547a29d814bc206a0a5c2a3e1c0c86b603750525829c81838151c90cb0c3d040042c88296c21a885ac4294015251a6e8c9f0d190b5a4623217380c74305a1c4e86b6036308eb8477a18890d3c8d3f464f832981a6e0cce06af816b116ae8594059390db8200219880d100d3702392151122fc05ac45aba10a0224e853c433321944687c1a210d148d16464f832980ca806ae069d035680b588b57430f22c9c880c361c44fc1ae437f411e1188c8bd60633214400a4a850502640243d113426aa23ec385e080088ef4473211c908b2045a24610590092104b0103505a202fa114482422315d0a04050c14750501090911f30ce3081a4232048486cb21b311ade0d7606dd81b6484844820633426ec27042c9c31c42719138e89eb137710c1121f0400449f01001093c09761d75047844f7811800a4a88eb450390d5863321711232a38aa1c5e8ae7435c8df786bb06ec82b00aab835c8375c292c35d86f342cb8248413004d3c287c487c243d1c5686bc1b350bd618cd08ee423b2117886ac35ad0d7086b6035c81b181b2e44ee13b491f40d8d0c1b18af06b606b5882b835b0dba86b786e6835b06e5864f86658200a10840844271e0c4485de05df82a5c3e9435ad0d6c424e08028478423b223b911b608de0487a22e8415c13004d342cbc487c1ab862bc357c896c22d848d416802ad41ad87034319917ce17e6193e06ae225b049642860c57823c224bc292c11e1123e14960ca232ba193c8652464f832980d040d5f236d0bd70995040144d52215c4d3c255c17bc8534108d0a3a464f8682840d2327c64f4315d219e34de0ce28ce6464f832980d5c0d0708968a3a8200a3119192e0c9a06332389d1c548e2b435b01ae40d7806c6035c036688a2c1ae46c7c1d001dfe878203bf03aec16b48720077d01e111e0e078605db82ed821f8171209f209ef0f4b11921f7706b90e090ec7430c8eda823c23119163c07a943f52186411be047642bf21b190d6c37ee20e2381a09e4050914751097201b0ca60cf504ae028484e685eb014184cbc2d5d0b3c45ea1bec8d6f1b1d05ac488d0b5784ab09c7850b84d28336219446af4100511dc8476445d011b8415c35bc367410050e208e26435b01af01ad606ca036491458880111186158c8f8365244650d6c08de21270d6f0dc508ef4311227fc0a004426094a263a0c1231ea13fe28ea0ca233ba12fe131a11de862244fb027dc51d41400595c12982dc43899214e42d616b48c4642f4017a80b888c6642d011378252097785978c7a88801112830b0c8f86838a3a8477a1889124e0b3e02392315d219e198a2200428a11de91320c4506b60de9061a02f90c8f828086388200214a42b241648164c44261ade06ce0921044108a3062243248192862bc18890b6205b218af08ef4473211c9122c0927090908ef4311216781676048445950c5785db82ed82e242cec886c10050d948d97435b01ae40d8c06b80477222fc415c1ad836542ce80b3808ef431121650164e0484462ba19a119561ac6087c243e193e0688150f0c6a063f0c57823c211d911dc846c21110401423c238190e088706435b01ae40d7806c606cb835dc08ec88ee422f022fc121e846c1057042010570634179f08ef431121a210d148c9f0653019940d5c0d3a086c816b116ae8b2602c901211167c315e11de8937024e0484859d8c57846d890f82c8816b1152e90760d390c57464f86ae8623219100c8c15fa1a2c86541ab50d274328869c8344a1944693c100508f088be045d909b835c8d978200a11e11c4e8e2a4715a1ad80d7206bc036301ae01b3442b2080284784388238990d6c06bc06b581b280d9204764477220ad11b6424a0d6c389e0d7808de2059109810570a3a450b04848200a11e108ec88ee446d81178117e090f4415a365d0d721ae21c4e908f435b0236c0d8c11da1174243e185e17120980135208f08e274715a1ad80d7806c606cd1087822f090f8487a1178477418891a5406ae02bc2167062bc19441a4e2b6a080285a4042b0237808d8085a05a38aba864f8d3783288d1e8806a389d20a69070435b06c68200a11e11c4e8e2b435b01af00d800d9a02282114510ac41020802870e481e21af010ac0d8708a10401423c2385d1c34870e435b01ae40d780d6b03650363c1b0e411e080284784713a38a91c5686b6035c81af00d8006c6035c0366808a084514415a1078087c04744497090f8224011d11236243e1674121208f08e17470d21c390d6c06b9035e01b281b1e0d87023a2114108a2891b0224090f846d090f83648476823a222ec487c17a86334114108a28449043f082b823c21b081b2e04504228a22580880243e135e05090257099e8200223bd0f7007c907e510118200223bd1f2e0fce040d212110ca48ca6199d0c4643260326c63341af06bbc23bd0c448c9e43292327c194c0cfb0667014090c4a1212

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17493 21588 == pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17493 21588 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116)) (b8 : f 8 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b52 : f 52 = false) (b56 : f 56 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b80 : f 80 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 52, 65, 73, 97, 99, 104, 112, 136, 145, 153, 160, 168, 193, 200, 207, 233] := by
    by_contra hno
    have : (pos 8 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| pos 52 ||| pos 56 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b26 b32 b36 b48 b49 b52 b56 b68 b72 b76 b80 b84 b96 b100 b103 b116
