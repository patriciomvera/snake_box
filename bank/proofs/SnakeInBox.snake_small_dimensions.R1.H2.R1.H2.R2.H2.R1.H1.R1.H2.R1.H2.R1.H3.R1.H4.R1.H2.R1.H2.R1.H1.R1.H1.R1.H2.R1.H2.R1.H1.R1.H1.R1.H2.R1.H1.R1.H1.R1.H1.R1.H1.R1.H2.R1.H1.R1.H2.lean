import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113810124955783)))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 97316511015053) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702591025301) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802102669463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)) (.fork (leaf 43435608825863) (.fork (leaf 98530627489893313900199942) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59929625468997) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327403610181) (leaf 64327672045637))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 122610110881943) (leaf 135804250415255))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332690018385))) (.fork (leaf 53332690018337) (.fork (leaf 53332555800657) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4505991) (leaf 4407695)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))))) (.fork (.fork (.fork (leaf 4555191) (leaf 4473273)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618)))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39998783592))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 44297167421))) (.fork (leaf 5456447) (.fork (leaf 5489301) (leaf 5538459)))))) (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 46176444995)) (.fork (leaf 5653161) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 48458424905))) (.fork (leaf 5915337) (.fork (leaf 5997267) (leaf 6079197))))) (.fork (.fork (.fork (leaf 49935000141) (leaf 6161127)) (.fork (leaf 6177513) (.fork (leaf 6243057) (leaf 6259443)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6406917))) (.fork (leaf 6349397) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87a9e8cc30043d920c470b238251c11361e9b05cd82d6c13b6083b0ecd8d182743309f110304a8662ac60bdc990cc7f044e52381911f089062683316fd059e4906653622fe89c0cc7d6c3d361ddb100cc5a2419913fe986998312a5fd31db10b588564468d23d690bdc8226465d20d4f0fbc85a2c2e660ceb0f5185a8c628216430b7782f74145a15c304f74cba6100208d10fcc85bbc2e5e33690475833ac1a66173304998212c3b0216f117d04eda6188e089b04ed4cda63d4629710b514f5a618020b5d066c87a842c720cc90ae78276c11360c47059e85cf474d30bdd1534c770c2d46090504758b1a61a661e8a9a34c200410d60a6b0f35834cc116616b30f15823ac14560ab30b5187604535209ef0406828b42dde1ed516b04a6a63f8615ce98d4c30046c52084114d8876c42d621e2d0b16856442dde09ef1088823ac19d60d330b9987a2c2d16084b14e48cca44e5316bb1d208aca6113617da9994c5ee411321f7906a78be842b9e1d7110e482b2419b209db1f24821e26c533f410f16858b42dde09ef1088823ac1a661e8b1be4490a6199238298f84832a250530d5105a88353c2dde0a8518a04df263e361d9b1fa08226c1736162d0b5d8251c13de2b09043c8a72619b215cf10e4c32143f8609049764c300416b61f5b1a408226c3d361f1b06238776c13762b09066482b2410f215c10f50821025e930c010ee687f3441a23f41067782d6c11360c4715848952674422dc104204a5262cda3fe111f08d9227c93089b06238ac226c93080112c4831043b0209330559834cc2d660bb3054582f2c11d61e6b1bc485a8c4ee22fe09bc4c5f343f9a20d10528833bc69020899042c87de41a9d2589860082d746ae20b5b0fad8226c3d361f1b0623826ec17f608411d8487734179a1fcd04f7833bc2d6a34811584857d410f20a7d1384c58e416793b099e848bf8256130b5d05418320c16793d0984008982457e216a3047582bac1a6608b3049987f2c62221d809304c200410d61e6b069985acc15160bcb0ab5823ac156609750f518760419821ed50eea85d043ef20b4295f8c20044ee20bcb0be587f2c1a6617330459824cc3f661e8b0f5985ecc2d160aeb0ec08cf843d4615d51a788b3c64e220bdc9a78c2d742e7a1ebd0b218290c167a16510afe8ab842f7127718400825d43cea2e710bbe876043baa0bdc9ab8c834450e12571851685bbc52e315cf0521885c63b860bdc9f38c28b463012e71849982acc1a6616b305e5823ac3cd61e750b5187a8c2efa16bd05ee4a1c6100222d1101887db419de2ab10aea8760412660ab3069985acc179608eb0f358e6c67ca216a294d8c28c4726215cf04f78bac63d161fc306998eac611d616a29558c20042f6a097505e585f2c3f960d330b99822cc12661e8b0615821ac3d66168b049582bac3b0216a30f518e4c42d6229310ed84e4c62da237e09498c5644606217b904dd87a6c190e323104f78203449c132318b1187a743f1a15c3049682f7411a2164306a74c0c611322ae09018c300419b20aa10ed88573c3eda0cef1ce8825d417960d330fd987a2c63c139d184008575415aa1d810b77824cc145a0d3304f7823ac3f8616a29168c300410821f1b0ecd8226c173616bb04a38ed4241a31dcd05e685f3413de31810b774ed4610023a510ec0824cc15660d330b5982f2c11d61e6b0b518bf847ca309750f3a827542efa0bdc9d28c200416ba3b11134885ee41132087d059e879f419060cef0aea825d4179617cb0fe5834cc2e6608b30f95821ac3d66168b055582bac1a5a0bdd157087a8c157a0d4104d649a4616ba15fd059e85cf415060cef0aea825d417961fcb1448c34cc1166086b057582f742d4627118ee18573a76230c79043c8226419b222110b5885b444c221f6d06778c4462baa09749088c5a8c3d4615c3052182f724c230bcb069987a2c3c0a15ce9108c56443eda0cef0aea825d42f9617330f5985a2c55c13fe18b818bf863eda0cee9bf0c28c42b9e09ef15f0c7f0c160933e19ef088f86190a15ce9ef0c7d6c3d3609bb043c833642b9e31e18f02824143f8617d09770c573c190a1e049370c2d6c75c3089b0f8d4ab86158216f10b9787e641a9e0a850fbc49386180216bb04dd8226c3d361f1b0fad8210414621db10b58828b42b2216ef16b0c5fb41919356185018240c17b939618ae282eba52c30c010f6485aec137615bb044d87a6c2b361f1b0bed87d6c17b63a411a30c33241592084104f88354440c30ca91fd0c7da42d612fa1844c87e642c8a172e9dd0c5b242e260ced0576879727b4308010f0882444620216851c908760412661f330559834cc116616b30685823ac13e61e6b119089c843f9a08831450c5a8c3d462f210f5e876e25e430bdd0fbe856e24e4316c90b898264c2b2609289190c5b243f3e0cef04944d48616ba087d0bac4e48610021e5504aa82dbc3c3e34011b20834cc17953a2186008808415921ddb05ed87a6c2b361f5b0bfd82ec413820bf49010c30042d821dc105d88b30417e93bc18f6482ec43b621f510618832a25b830c011d60833243bb60bdb0f4d8566c3eb617fb0ed885a843be93ac1860083284134222c18ed8877d459831f5b1a60c7a6c17f524c1860082d6c13b61db10650833227e831f1b0b4d8226c3d360b5b04ed820ec46830cc9056487b2417621db10fd487da4195131418be68350c3d453e418f16828d417e936418fe68220c2ce93a41860087b24137615bb0f4d8566c3eb60bdb066482b2419421f090b5887ea41951378185a8877c415922b8185ae8276c2bb6089b054d8311c10b60b3d049a85f0263030c010f64876c417620a310b188ea0616a21f511940c21041952169b1640c7a6c1075348185ae82d6c3eb6089b0f4d8311c13760c790bdc857f415060b3c9580c20042d9217ef0f4f87b7c4c013501860087b242d221e910b584c406100216c90f478563c109e26018ec0824a43e6632018459827ca440316c906a782b3c12513401840085b24126616f30ec08227c1251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb13068989e3417ba0b7d04828573a4f1b2dc5055e884342e5d338d9a40831e441a216bb044d87c6c791a1e2d0b77887d4196e15e9104685c5414862a8d856587a8c196616ea9e46c30043b620bb1055082104511b0d51175a8353a411b15e90bb685c543e960ccb0565834cc11660cb3043582fac2dd6250d963c82f72721b23e10ae78240c5419210d847c87e641a9d2e0d90e4878142b8a1e210be84a8367dea0d3305458d58418d6173304398262c149621c90f02827bc2da2162d0ed882d6c6902089b044c8311c43f12df58b8a87d2c4beb0d3304358d58253eb084104a8832a243eb1f6d1dfc4fbd63d16086b05ee825f43afa0904957ac33bc3f9a27b5065b857a416da23e10ae78edd42c060d0305ee821ac6eeb0d3313bac7d2c2e293b758b8a820043e960ccb0565834cc11660cb30499821ac3f9616eb0b5187a8c3b860bdd0b5e825d464eb0a6105b08760278eb1fe506544b1d62d4616eb0b8a832cc1595287596408591a60eb1d6304a28871416252fb58b99877aa6f6b089b05ad49ed63f122a050b368f99419b21703151a8353c150a35351a5a8ae5418823ab50ae74bad62b220b511b328a0a2756b2a6915528ccd41a661643165ac23ac3d4534b58ae78a9a4592a089b05ad897942b2233350b2187a8c766b2759057c4acd62e66168a999acd8d417ba098b0b99831aa6a6b089917ac8590c1a8622650b998262c2b9e36359534887247c2a0bdc951ac30043d9223e11e2a8226410b20c590fcc85cbc71aa1e7d0b1c8573c10821f1b0b4d8226c3d360b5b04ed8221c107625e5046885d44195232d50b6887da43c0a1f490f45875c4627132d58b1187a743b62092d0fc68f8547b8938d584008300416ba16230f4e8f594167a1fc105508311c529215cf044d88a1416b608870b20859143b6216b10fc5823441a66092d0fd987a2c3f1a17d10f024f156782a15910468835442dde2b9513ca82d6c113615cf15348b2524f2b15cf153489652572b0c0105ae857f42c720c79196c821024b2b1623164a8226c2d7608c71b8a831e43b6216d10f028262c2e661683063588ee2592b0b5d062382cf42e7a0bdd06358f8547e2b173304c58a7226e2b16230f4e8221c125a1f8d1f0a82f742daa0a430f51833ac2e6617ed049585a327c2b08010435831ac1a66173305e5821cc13163c789e0acd054582b25e50ae74d05616ba0b5b0bad87d6c11360a9b0f4d85eec188e0a7b04dd831e42bfa0b3d05de879e42bf135e585de82cf24bcb16b105d885b443c0a1e8b04c5834cc2e6608eb063585a8c3d4625710fe1827ba59cb1e9b062d4d3963d920b5b0bad8226c153617db053d832a411ca1ef893b2c312c10d61dc519b2c278c17b923658bf6835727acb0c0105ae8216418b2396584208a596167a31658ecd82e6c128d3e658b8188f8440c936658b77833ac1a8617330b4582be244cb08010bd985a2c48c93465847285fe248cb1f7911a28280414a130658f0e831a240cb15cf17e283104564a0d4f1552834cc17660a8b0475884142d463141141485ee43f8616ef04dd827bc3d360a2d0fad82ec2554b08010499821ac3b023b2505ee8590c3d462f590575856f411661fcb063a8588412e93b2585ec8a9a2564b1ec906a8821642f7216bb0f5d826ec11360a9b0f4d85f6c2f760a7b0fad879e42bf216b10f7c8210c2da208e50f51832a411d616310699827bc3d162be097e2ce51411322ec506a787e64738a172e91e2c5fb416853dc585ee8b7162ac629c49ae2c2f744b8b0d3304354e7163ac629c5858987914438b1deb0b998212a5d8b0801060082d745eb2164306a18d5143ef223450fe08280410823ed905288766c17660b9b06998251c10d60b3d19a2c79f417b9234584008a524148222849aa2c2a2c7d0a168a9ca2c2004180217b90b5d87aec1376089b054d87a6c3e360a5b0bed82cec2f760c470413829ec3eb60c870420879e43f8229b114a485ac43b6215911c428353c450a1e410fbc8bd641516168b0b218fa161a6617330435833ac17ba16a30fbe8a9a2450b08010ec082384690b09330699826ca710b1ec905ae87c4c2c461e9d0ba8823441952092d0f8487684176a174d059e82ba4182a1f150f2987d0c13f12105844c821641a9e36058fbc823e41a860a509502ca3e418061603068182f7410d60c6b069985ccc1516087304c58292c57f227f9843c8efe64e523db895fcc33646bf21fc114e485f445dc135f99edc891e418f208990ae7887e610020b5d0642887243c0a09050be88788c3c4208f906a783164167a0a391cb04a3e610020b5d190c8ad641a9e0a851e5c8f6e418f217b90afe8336448f20b3d0eb688ee410d60c6b069985ccc179608eb04398262c2d4615cf0fe18f1e645321e04963cc5a8c68f30b7d0689491e618021ec906238591c128e089b0f4d82e6c16b609db041d8766c757123b98b9e8d2627b730c010f6485aec137615bb044d87a6c2b361f1b0bed87d6c17b63ab9842083324159216c11d0c4f2e618020b5d044c8bd642c860d431e6c8bf6419b23e39059e879642cb208410b9787c6c113609db0564875c46932086b189cc34cc3f1616449f1cc20043cfa0bdd0ae7821ac18d60d330b9982ecc1516087304c587de43c0a21c90528828042fa12fd9840082d747db20b3d0f3e82f7410d60d3305d982a2c3ef20a510500829043cda26089f6cc300416ba1e59043e8210410f232d98f8d8226c2d753cd986008311c128e089b05cd8276c3b360ac90ae0821025eb308f90f5189d662d16173306754ad6618020b5d14b088f847a322799042c8316410820b3d0f8d879f4113609db0564875c43ada2fa10fc58212c1a6617330435833ac3bd60bdd102cc7a8c7f330abd05894be6618960d330fc549e6610020b5d063c85ee419b215fd059e85cf43cda34990435831ac1a66173305e5821cc131615cf0f0288724453317d10690820843ce9349985ee8a9a42b9d389986258a2661a6615ea984cc7b241aa209f10b58857e43ed20ca90f3c830ec2b36) (ReplayFast.packedGroup 6 0x21109e19c30043d920b5d04ed8576c3bb6089b054d87a6c3e3617db06238216c3eb60841059e8a23410fa1fbd0be089b4c13e20d4f0654856147f412ed386008ea043d9126d3860082d743e360c47042082cf43c6a1df10ae085cbc75da22029869c7f0466a60bcd04f7828c42d6a399315c98573a66a729b1040082d745b2615850ae78353c57260cc91cc98276c3bb616b50eba8226c3d3609ef062387d6c3f860b3d0f5885a8c2e7a159104758d5143ef20d33054c824cc3b012b93850482a24175e3d93856c8e04a5b273e930eba85a2473270cc90ed08276c11360a5a9f49c300416ba24c10ed88226c3eb60c470f4d82cf43bb60bfb0fde83324134209f49849c7b243b0a2ec917a48ac24188e1647123c8226c3d3609db1260820ec47c20cc90f168a6c43e1216ef0b588b04c1951261395718884c3d1e1d8513fc4884e2d0a24129e09c7b6454d12c138ac885d4464b924139df188062702708010ae28312c14960d330b998342c166635bc9df1c2d7413b60bdb044d8566c14b60c470bfd82cf47c8216ef0be687c0c5362168904da8768275c70ad90ae74ab8e18020b5d14118efe448f20879059e87a3c2e7a168511518210418823a210f1a877343c5a162d0b77827bc3e062c3d144688e8c175e2cdd04ed8576c3bb6089b054d87a6c1ab6167b05bd8216c3eb616b10f448be8c1a9e0d4317ac8226475d92fa386ac85f043be209310fc287f94104923a384008fa8c2b8a27650699826cc1a1615b90610833827d4708010aec8276417ba1d810f358ca8e2d660ab29151c20043d921f1b0b4d8fd0411361e9b0ee6878b42c5a09db041d85bbc13de0cc90564828243ae22cdd05d787c0c587a15c50aec8276417ba086b0f35832241a6616b3065487e2c156615f10ec085cbc3d3216449411c22142b0a1d850ae78353c3d1e28430f6c85b646e860801060082c0c7dea0cb905ee834cc18d61e6b054585ccc2d661f79047c8262c1566159106a18788c3b0216ef0582831043c5a16d1042089b843d613743860082d745c860c41042087c6c3b36089b05cd857ec128e0b3d1f2085bbc2f9a31bc9721c20043b0209330559834cc2d6609b30685879ac19c20bdd0b4c876e250870c0105ae8e60c13b60bdb044d8566c3e360c470bfd82104167a1e351f208ebf417e93983866482824750615c5166e82eba5d0708891b41c57c43be232809d41c200418960a4b0b25834cc2e6608b30685831ac18e6158b10e487814120a17d104108770c2b723303858182f7246070c010f6483364780628fd0ec282ce419760abb044d82a6c13b60c9b0fed8332478fa0ac89101c25b473893c03860082d743d4215a106648276c17b6089b0acd832ec188e17fb059e8a3f4110a15850ec28573c1a720d4f0f478dbf418061fbd04fa8773448f936fd9f20877d475fb16ef0ee6858b41a8609ef10e487f0c3d163c3d05514a3f672da1e8f0b4287c0c46f92f7d8f64833241592088904f8832a266fb09db066448df6733a0cb7135e82d6c3eb6089b0f4d87c6c2fb61ddb1b3e4b9f6566a0b0a9b3ec7db418021ec9066482b243d423c7d8420827c468fb0c890654491f610020b5d0fe0878e4167a15cf0b9e8a9a417ba086b0f35834cc2d660d0b05598d6f62b72341d0f5c4e6f63b8a389906894c6f61a86314117ac823ac2d3235c4935ec200418020b5d10688bc74473a225d0adc87ae43c82203d0f3e85f743ffa3a3d05d88f2343e36089b04fd857ec2bea09c1069a8c60411a209ef06a785a6417ba15cf06358973443913a3d8b16827bc2b9e2eb110e44f0f61a6608ea961ec312c14960d330b99823ac18d62110901ec200454ba1e2d0b1685bbc13de2e1d04108588449ba0d4f06008db7410820d51160a4c7763ae21df10b978bb7612da30749b6ec7c6c1936089b054d8276c15761739166ec7a243eda0cc8926ecc50477da0c990b4c823ac19d616eb069985ccc19660b2b0f95821ac2ae60aab056582f743de217150ae182d34129a0b9d0ace8243474bb0d2d0b564a97647da3c8c992ecefb41a9d225d868585c2c1a6608b3043582bac2d461ea3138882f74148616430b778353c573b1e2d19cec23441761239d85ae857f4713a3c9d043e82cf2733b08010af485c543e960ccb0699822cc1266170b0adc8ca7618c21d610ec04f27616ba389d059e82ef467d9389d84a3891e417360af50ecd8f2325e3b0c010fe082a843b621e2d0b1685bbc13de2e1d0f5c8342c2e160d330459821ac15d62110970ec2004483a21110435879ac1a6616b3068582acc6fd9341d8f2087602483b0801047582bac1a6608b3049985c2c6fdb1d810f20856e277db0d431d9a8c50267db25ed11f6c326c15360abb059c4d7b63d120cc892f6c3004791a08410f1682bd42dde38ed044d832ec16713aed975a832642e5e1df1056485f042bb60a9b042d4e3b613b60c7b066482b2461321df106a785cbc1a860c9917ac4cdb616ba1623059e87a0c188e089b04634e5b6721a3fad05dc8ac2469020947106882e6c3b3623e11e46878b42c5a0af50b77827bc5c5a27cd1046891e4196d3fad91f088eb25f5b0d330ad54deb61a660cb3043585bac422133ad9ff487d2a475b0c0119c6822647c9a0cb71ba688344645a173d1196858e42b9e25e50f60821043e36169b044d87a6c13b6083b10568353c2c862f589056c7b243f3217510b97832a45b8a166d064483322465b0b5d059e8251c17361d9b1e46878b42c5a16ef04f78b8b614861ea30475834cc3d1629c89916c8b342e5e39cd13e68f5941a9e2f5906a185bbc3c5a3c8d1fa08df362cda39c493e6ca6c42b9e1db11534858b417ba09ef1f8a831aa4b9b173304c54e73610021e7d051c82f742b9e0baf063585ccc10e6098b05258b832459b0b5d0fcc859641a9e2f5906a185bbc7c721e2d059e8c5947919374d860082d7416b62ec9044d859b43e360c471ce285cbc729b1659052c8c536167a163904204f9362bd2176d0b8a87d2c11960ccb069985ccc11661e8b043585a2c17d6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01050882f8410812067840e85ea27f4f0bab0bd5822cc1966170b0b758a282674f1ebd05ee48e9e2ada3da7840e835725b4f1e9d05c68a9cc123939a78ff68a69e3e3a0b9298d3c30042d9217130488834443bc20c110fdb8293c108215e90f8d8326c11360a9b045d831ec140e0b071a6385b3c538e2ac7066f88b1c5da60a6912138e3cc10d60a6b0699822cc3e9608eb04f98286c125209650b8a878bc3f861de505518250c172524279013834cc11d6250b0f174809e1002093304358206c77e60aeb045985c2c3b7215b9054c85a643b021dd905ee4a71e2b5617ab0699832cc10d6081b0b758eb1e71e63bf29563cf2ac196222c785c682fb4598f156d06ae4d31e11a215850afc877e42eca1f589063c30043d921dcd05e685f343f9a082d066f8757c18be24db16258d11c2d9e08d10ac28d12c3bc20c111e45821042b621f1b0b188226c19520c7b15394d11e12f22e8705d0824441a221fb70527857a47b0e36cb1c79821ac1a66177318c34f61e49560a990edc87c2c19660cf318c3c55b411e209489f43c2fb42cb92e8784008d12c192a09950eca876143c5e0a4f1c8383454441616f304f9834cc11660d0b0545829ac71e62d5b054c87ae43b721ed9052082f742c8616f89c83c30046c763c8b1cbd8c16c18820a99042087c6c1936089b054d8276c1176157b050382c1c2eb23bfb0f5882734153a2ed29bfdc24a416e209489dfdc7b24156216310ec682e3419520cd50554821a475f61eb90edc82b643ac2096f166e87eda75f716c9068582c2c2e160d330b99822cc2de61e8b04358206c12d60ccb04948b2ac2bca1ed90b8a82f7414ca16430ede826bc4af70c6305624e5ee180216c90f648348c2e4636cb1c79832fc117e0c41054c821ac18d60a6b0fff821041a661733045985ffc3e360a8b0fa58262c13e60a2b0eff8226c101a09ff045d82cfc2dfe1759067f828fc3efe177f0ebf825fc3cfe0a7f043f85efc3b7e15bf04df87afc72761eb10b68858c45c960ca9055c82aa4107e0929055f857942d7e17150582855e4187d393b8b64856445da616f90534825941251363b8f6487f04146216b50f668341c3e0e089b0acd82d6c3e761eb10fa8832a414d21f030b648d7ac15322cdb0fdb875843b720d0b0b8587c2c1a6608b30659875cc2de60ccb0679824a412ca0b710b8a831242dca1708966dc7c24153a0ae8926dc30042fb61fdb041d8226c15361e9b050382c1c2d363f0b19adc210414623d5b8b5a87b325ab708010f74827a43c2a220b158085bcc3de609f30b6c834cc2e6608b306858262c14d615b90f5c820842d3221710b824c16e10021ec90b898e5ac6bd63c8b1ff585b4415621631065482aa461361d811580824cc16661f330af2834cc2e6608b30fa5823ac13160a1b0b8a85594172617c30651875e41609309b8b6485c4c2db20c610fdb8b86c3d7221f30685834cc2de61e8b040d824a45c9615e50be185c542aca0b92970dc300411320c9904d7857c46036089b0f8d821042c6a1d8d0be08b3943c0d301b8abd85f1c56e53feb860087ac416a22ed304208326c15360b07054e827325bd7161d05c94d7ae100216c90f6485c4c3f820a310b5a876043d9a09330f998341c1a6608b3044d82a2c3e9608eb04f98286c16b61eb10ac887d4419520a690494825942e2a1de505c98250c19460805057c4e5ae10020c010f6485c4c42561d810fe085b64791615b9068582c2c1a6617330b7987a2c10d6081b0bd985a2c12d62eab042082d443d6216311725832a4124627f30be182aa417ba0b93052885a642aca16f89755c7c6c1936089b054d8281c160e2cab1e55c32d43d992cab8b8982ac47b9524ab860082e841a221de106088293c10821f1b064d85a6c11360a9b0f4d8281c160e083b0f178200458561d811095c24cc15660d330b598342c3cd61db90adc85a643db20bdc9615c5c4c2db215b9068582c2c1a6617330b7987a2c10d6081b04b5832d43d9a0cb11ee5cb92c3b1a092313f985f0c19aa0bdd05c985a6416c61dbc9b65c200418020d231b858d12c1a221de106088293c108238f3064d85a6c18d60a6b0f3582a6c3d361733045985acc160e083b04c5827cc15661d81065a87b343c5e16d91725c5b243d9216d10b1885c14195215e50554824a25897338b0f644d12e3d923d8b051885ad43d9a0d0705838226c15360b5b0fed8c604671717e9040c832a27b170c010f648f22c630217e9040c8bb4c195217db041d8226c3d360a070b4d876344517163504204f22e18020b5b0bad8226c15361f1b0b03821047e17163505a8876326e171d850f818293a76170c011fa08e8841081230b85fc826542bf12d0b842c831e26a171d8505274942e3d4616a30b218250c7c15210b8ff68334a7c1717130ee185f0c4c170bdd05c9829ac641708b3050d4882e2d921ee904f4824a2681716f304f9877cc1a6608b30b598ffce11d60a6b0b0d8efca4fe71dc30f174efce2e261ea30b518590c12862df385ee8270c172525f385328326443e6171498f9c7f0c2e0921f38fa58332c1a6608b3043585c2c71e61eb89979c2c4c45e7297305754f3ce1a661f4a9679c78cc14a934f392e287d2a49e7171d04944e3ce3c0633029479c5ccc125530f38ad5876ac1a6617330615824ac101a0a8c95b9c338c1589337397d6821aa46e7096d06ae4f5ce2b5637ad0bd54d5ce3eca0c6892b9c2eac1a262973845982faa62e716eb10b9c32cc2f553e7385f58b9ce11660baa9b39c34b4155926738f5c828843b712a738472877e264e71d85063c489ce1a661e8b0b824b1ce17ea3473844d857ea48e70c010f64826bc5d06096e9039c5b242e261e290f52826942b4a1da504b38759c18ae1657067b85bdc16de176f0bf78207c183e1dc9041488c0c4c260c03184987a3c2d0a2cb398698300416ba253306648276c2bb6089b054d87c6c188e085b042082cf4511a087d0fde8c7742f81253385048f0cc6bda0baf0ae782b64750615c49b19c24cc15660d330b59823ac3cd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d0494827cc3be608b30b59829ac2c360bdd05c9832f4183a088c93dfc5b242e262ebf058e85c74125216f30ef9834cc2d6608eb0b0d886fe15461e4305c94bafe3cba1f0d058682a8c1a9a2e5f047548afe10360a1b0699822cc14e61f3315bb87cc2617f1565047c482fe2d920929141f87594467e0d5c9d9fc207412512b3f86218ccfe16c60cd2919fc788c14260cd2969fc20042d921ed10ae88b19a527f171305e1829341726161d0f2e4d8fe2e2616a30f518570c17862a8e911fc7b243fd21fa905644d0fe2d920d5d1c1fc26a41291283f8b6485c4c2de6081b16f5824a26fbf246714678564441be1d9510ef87edc2bd208d11a2585b3c19be3d171c774877e194a0a4f0f818cb7c776d26df8b11857ec118e2c76996fc882c2de609f30ef9823441a6608b30b598ffcc2d9d20df9d7787edc62be220b0b79827cc3be608d10699822cc2d6616cf0475829ac2c36211698afcf95c3eda265f1eb74b97e1a660b2a9b2fcd1f41991265f860c82d443ea2201f17cf8226c13b60cc9142f832245da5285f86008930413421d851f4f4be7e18021ec90f8d85f6c10820ca9061887c2419921ddb0f4d87d6c3b621d8516f78fa7e149e1e2f0efa8300c4a1608eb067582bac2dd60d330b99822cc196616f30ec58312c2d16170b05658f07c113609db0564833241412211f064c829943d721f790ffc85c52423f0b851d0f891cc2dca261f856c85712743f1fc10544825bc2dca3d929e0fc5b243d9217db0654829a41252081d141b4807e18021ec90afd85fec1136159b0f8d85f6c17b6242904204b7be565e0c009af7c24cc3e660ab30699822cc2d6608eb050d879ac77e526ef8acd82f6a75df15e915b78f5bc7a2e2cee9e77c34cc4edd2cef96258936c19be38ef8ab68fb3a51df344b066f4c3be14e61e730699832cc2f56276f8ab688e9c5add2b6f93578dabc6ade3d6f846885b3a5adf2c6f06ae4d5be2d921f511b97891bc149e29c71c7988e9c10d60a6b0699822cc2ee609f313cb824a258df1fed1a37cc23c12b9246f98378293c3ea2372e9837c5c4c404e0d33068587d2c11d61db90adc87a8c2d461ebd0fbe8250c16f20bdd0b8a829ac2fa637b69f57c57ec75c208409b57c55b47aed26af846887d442d9e372f05278e33c12661f330559834cc116616b304758286c3cd63ac69b97c761468963e2f066f4acbe3e3609b5042048cbe180215fb05fd8226c3d361f1b0bed87d6c778208409f17c30042d921ec90ab68fb3c2b561dab0bd5834cc2e660cb30b79821ac103617f30b758efcc180629cf0494829a419522ed30bed8226c16b616bb0ed882a8410f129cf840e82594439f1f710bd44fb3e2d92171311d38357412ba1fed1967c5c74163a3ccf849482e4c3be616b30b0d4e33e653a08009467c2004596e3b37113b88a3c3f2a3d4f0fdb855b47aee1d85143b4f53e4a9e350a96a7c24a46a9f320105354953e180216c90ac285b3c3c5e29c713878281c2c0e089b054d87c6c2fb6175b0aed87ac42da21f031285823ac1a6616f3061582cac3fea398f04948b23c10820a31066f87f0c2e3a0d4c9cc7c7b241552081d0654835743ed2166d066449a3e3b8617c31547c2f7418860b929147cffdc4a1e1fb69647c7b2414d20ca904f887db41591308f8b6485c4c2de6081b1b87ca69c1251270f8ec682e342c6a0bed1a9b48c3e10021fa104b0876026a1f382904204943e18020d31060c82ec42eb63c8b054d87f0417020a7b0b0387e1c171a2da705f685b3c6a6e29c705d587b84116615b29ffbc20042d921e9d0ab68f5dc5eee15ab069985bcc71ee0bb10bad8f22c15361fc1053d8581c3f0e1d8105c68b69c3ac20bed048e85b3c149e0aa91f0b824a271ef36e7162582e342fb6089b05034bdde458e307705038aca458952b778400879842f421d809ebbc5b242e2609330f99834cc116615ab04f98286c474e0d5d04ae8e9de734e0928953bc2fa43fd20ca8913bc7654172a3476963bc7a0c17e934779ddb87edc7cae3076943bcca74149d307791638581c1536175b05d84dede11660a1b05c94eede2e260ca504528293c135e096d0f818758c162615eb05f5834cc1166081b05d582bac1aba095d0b5188ade3fda3cb785e982e4a596f220b0b79827cc3be60d33045985acc11d615eb05358586c68ad3b37987387634171a163505f68855c526d3537916383574546e1fb6949bc9f5c3f6e2e3706528bc5a5c6f2c371beb8f0dc1aba2a378b36880dc113628369e1bc9c5c6a152c378fba880dc11363e57141bc79741a3a38d6901bc7b243d3a09db1e6b4df5e63ae2f1693ebc5b24458e156d0ad582eac1a6608b30b79823cc73af092914ebc7dc4129131d79f2b87b243d3a0d5d0f2e859b41a3a3b571c6b8226c79af1787048e87fa410d20ac89c6bc30043e360a8704c382104165a168904da85eb276af0c0104ed82f6c1136159b0f8d856ec2ff60841043c856843be9215792cb8f95e2b560bab0bd5834cc11660cb304358206c17d616eb1a2bc5c4c12da35610f5185a8c40af0b1306898354c13a60b9293cbc20042ada09490f24823c42c121d8096cbc29ec15361eba92cbc3004458e0d5d0f2e87edc2cda0d1d0b8e8d79c19be1575056682c1c2e0e0a9b0f4d8326c2d0e1d87042082cb42d1217ac978bc293c46e627178ad5834cc10d638f31fd348c5e116608f29e8bc56ac2f560d330659821ac103616eb108bcd58477e53e178ec28d12c17620cdf0fad85c743d361e5d04dd856ac2f560d33065987a2c10d6081b0b758efcc18063ce7043c825bc19b21ee50f178774463e535e78f2e834742e3a0cdf065a82b343bea347306834db9e3d3a08191625824742fb6089b0bc34f39e3eb63c8b0f4d830e471cf09bb043c4a39e5b823b0a9873c281c2c0e089b054d85f6c2eb62c4b05d8856143b0a1e2f0b678293c3e06250b0475834cc404d21678f24825a412b92e678b1a8296417e217c09d33c300418f20879052c830e410812c678494876443b01246785d08c69a70cf) (ReplayFast.packedGroup 6 0x52518b89821ac14d60d330459823ac14365c10ba28de7042e255451ac2885c4ac8a30a990f4c82d92f0a30a650b8a561462b5617ab0699832cc103616eb2e085014618322af4bfc8c78442c9d5f9184ec85b642fc94f91abc89f444e7c1579186818f5cce7c14791840085c4cf52215810b5385c5c19ee0a0f058782404e7c215ab0ed585eac1a661733065987cac1036157305558246c2dd60aa305e182e4c2cc6096d0669875943cca1ef1069687ab2f52352913a0856a46194a1f030ac752a46194e0ca50ed354a462e2664910ad18768c46e60bab045982fac12da0912b248c240cb1227d1111b95624610021e550bb38255c16de089f2c08878ac12560d330b99876ac19d61e5d06ae82a8c163a0a1329d052c463d361f5ab988c345c16220a96b188c7fec17361dbabe88c56ac2f560d330659821ac2dd66c10b288c5c4c11d60ceb069985ccc1036091b066982e4ac22376110446824ac2e661dab1dd095382ec2317130bfa93e04e9c20d330ed585eac1036173306598246c2dd60cd32e08d4b8415456c1185ee8570c154574118f5185bac196617ab11b95e046106e2720ac08c20043caa0d5504465c0462d9217130f52826942e297fe18bb18799412896fe1840085b243e220a91054659f8616ba0c4705a382cf43d6a0802a5f0c2114198973e184b698782a7c31ebb054d875ea87c31fd50acc876f2bbc316f334f0937862e2616f30ef9834cc2d6608eb0b0d9cb82d3c30d330f218b2d2e3c30b6305ee547863b321dbcb0f0c2574163a4440bf70c5c4cadc20b9310889db86787a081aab70c5c4c10d60a6b0699822cc11d60a1b3970c5a8ca5c30bc305c958b8610021db90f5c82884d9c317610ec053386719e1db8ba70d1c04a9c3676105e185c4c6ac20a6b04598286c17260c1d30c0583862ef61e24a070c58cc3ca57f61868882fdabec3089b05438261cbf817761863c8b65c3df16761b6d08d5828ec308010b6485c4c178615c30f11929842b561dab0bd5834cc2e660cb3049985bcc3fe6086b040d824ac12361e730b7582f74172638ff060e82e445a7e1f912e60876043e6209291d3f8285418421768a530c5c4cc0c20bdd065e822f4a7420d330539878ac11d66a21060e82874d1020b930ae885cc4457e0b911dbf5818610d60c6b0535834cc2e6608b304058772c2e5609f3050d97c84e8424220a5d0c2a6c2e760ae8a9d0c5c4c1036400105c9830749c016da18435831ac14d60d330b99822cc11d6080b0ee585cac13e60a1b0551820042e261e4305c982c7463fe1e5d3780855f4ce417aa186a882102b543432115ce5aa862b5648a106ae5ca866d5e38cf138b58a8618020b5d1f2082fd43bea0b3d0b1a856d4108164a1844d8261a894308c3062c831e45b2e09f8a450c5c4c2ad608eb055187cf4d6417f218f5a82cf2be4316c90ae88a4fc1251772186a685934ce430d210f9a51c861a06160305ee56c8615361606b590c5d4c16854b21858e825741aba171d141f50c863eb66e21382087a6c2c7238e6ba90c2d742fb6083b35608226c3d3616bb0b23831e410f20c5913845048616ba08c3043e857e2dc430b5d05ad87d6c11361e9b0623826ec8f820b3cb510d3e041546088d0ae1832f417b942218b8987974183a0b9305e18c7fae8430a730f15856ac2e621f9113df8570c3c463a7eb810dbf041001502184ae82c742e3a5bc0bfe0cf9cc12b95fc1859685eb2df831fc306828253415fa1f210f9a51f0618b20c78bde0cfe6416855bc1847591d041a66283eb9e0c5bcc13e61df30699822cc2d6608eb05358586c6ac2363eb2e0cd584162545c18ff683572f3830b1d05c9567062f861de50582527063d9208d10ba88557c3dde0ca8bf60c237c2bde1e5f0bcf9db0658962b9cab60c78b4176166c185cf8217c15de5ac196258f9c2d5830c010bed820ec11361e9b0b5d85a6c95015cc1862198e043d454cc18f74827a42bd234010699826cc179608e1053a523062e2608eb23a0834cc183a081b05c957d064416095cb7a0c208c1726176b2ba0c5ccc183567418bc2859128e8308eb0b75834cc196616f30bd58882c1ab96341860e8790c1aba317304515b5063d921f130b1682ec42b2a1ef90432879e2b2830b1d0419823f416997141858a8882ca88216a2a0a0c77342f9a09b10ed8823443dde2c4aab20c34cc2ee56641840085b2415221ee7065385fb42bd2658106ae589062d9217130f52856943b4a1dc91c868feb2a8833c3d0b79591065f5a095ca220c25741aba171d34405a1062ea20ca8a420c7b4c3ca57041860082d6c3eb6089b0f4d87c6c13764a80a7c0c56ac11d61e5d062682a8a8f031713055182f0c2b860b93344082f74c70308bd066950e062e26088b0f458206c14f20b930be182412cb0315ab0ed5834cc2e66086b049582f7414860a8cb0c0cd58410d60d330ad588dcadd030a8704c382cb41759568185468a3cc3b5546819ab085db4b503086b17d68357295032d0b04205ca0610821e59059e58a061a2208d6a140c34443c2209b6ae40c3294164a08b6a640c5c4c2b5617ab0699832cc103616eb10df5a2062d921713060e82874799d60818494827cc11660a6b1ab05bc062d920a1d0686824a43ad2164ca380c580c1a060bdd0435831ac14d60d330b99822cc2b5608eb0b958286c8a020bc30f119f0028a03171305518790c17260b1d0f2e8343412ba1fb50b265f8062ea60b92af00c317c3c5a37dea700c5c4c3cba171d062682a343c560d2b0699832cc2de6081b068d882fc17257c018b898340c17ba086b0535834cc11661e2b050d82e4c183a0d5d043a87974189a088ca000c5b242e2616f3040d82e4c183a1e5d0b8e831341252088d0ad4834ac19a60cb3068d4c7fe100216c9058e825743cba0b4d0fda828742afa092905f285da42e421f34927fc21843b0138ff8b898570c17861e2305ee82e4c197a0c1d0b464edfe1002171304d9829cc3c561f310b708588474fe1e5d060e82c3417261e4d060d85ccc2e553a7f8b6485c4c2e3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd59046188c2a975315eb05895cea65dba0b96a9d4cf69c125163a98516823442b617da986998342c2b716da98699824cc461d75a98f5e8310c3b7241c906998342ab35308010b8985d4cdd5216190587876e417265ac906855baa62e2672a90adc8342c3e160d3306598206c2fd6402905c95caa6100216c90b8987df4180a63290edc8342c16160d330b9985bcc3c16088b061582cac16d6081b0b45875ac10460b930fae9aca44e421ee505b4855a410721f212a145aca62d920a1d0ed492b24168563298b6485c4c3d7a70290ad18768cb45261291d9f820042de609f30699822cc2ad61f332314584a610021ee5041c8782c12160d330b99855ac166646298ec082a6447895a29840085b243e420921221482da494920d33061582cac16d608232a14c79341a1a1ff4a214c5b24bf220b4b0b9987bcc767d7029930585c4aa0531e493d5882572805315a30ed18784abf931e2d048893f2615920bb12be4d2c443bb567c9840085b243f62087106248345a97930cc917be94f2615120840b1e4c2da4113943c98400823ac15d60d330459821ac2e160bdd0b0c876e2f39309d9068485f12d3931713066582bac2e2a1f530f51507262e26086b040d82e4ce02242d1066587af41166170b0edc56b261a66081ab564c24443c3d4ac98edc87de42e16167904598201415d616a2b664c7e142c494cc9864c829943c8954c985b482572c993475104d6513263dca0bc4bc64c30043d920c470b238251c11361e9b05cd8276c10761d9b0564833241912168931a4832a2f6931f090f1882ba2d6933da7139052d26180236830f6454d26146a0b3cb1a4c27c4108143498b7987bcc1a6617330ad587aac113a095cb2a4c5bc41a8945498b6c87602f29308230b8a85b64d49149498699824cae29309650b8a54526fea20d5cb0a4c5984d9c141498400833042f315e498400856e43c821eb8bb24c20043b0217992c24519263b8a0bc504ec82c22d49364510ec0529262bd61e12b924c5ccc19661d6b0b7582d0c3d455c49854c87602d893176d3fe08244ae893089b0bdd5512616421d80b224c5ccc3ee544498ac482102f0931da10420561264ce60800b424d46c42dd21ee904f4857a43bd21e15068a9a6243d4608eb069985bccb7120a173c0856e2610026389054085a04102e5108b1c4db6242e2e0cf705078882adb1308013cc48255c16de0d0104408d002f31359090bf794422d3136189067b82dbc103e5670b0c4c20042e2640890b0c824642d4e1717050782c3c1202220b0b79877cc1a6616b305d982a2c3c5615ab04758786c2c3608f905518314417860b9334408334c151a168d062685cb414b94089840098c242ece0957044f8267c1a0208811a00834cc3c5608eb2c0882a8c17866880b184d7424102e0a17288457426b2120837139085bcc1a6608eb055187f0c125d5909a88485f5c3dbe4070b884c34cc2de55109b7048585c186e0c1f0eef901c2dc1308010b6485c4c94e21e290b52856943b4a09670eb38315c2cae16f70bb7877bc15260cb72b3887a8c587a36330475833ac15d60d330b99822cc10d617b30b458212c1256096b0b8587f2c17d645f1065285c94114a1e8f05d785cbcc9e263f1b6f887a643b7216410b225b7c610021d8111d18276413321eb8a2f8c2004c5e217b5048887db4d9e220731849879f43d1e0bdd18de8258c16261e1321f087e743b020c51393885a34144215bd0f5c58bc619de64f10f478784492e16cf1b8b899dc419de69713278c2004c5c27f710ec085984166a15b91b20877642daa0bdcbfb8c20042ec21ed505a0825d43f3a168cb3b8c20042f6a20733ab8879f43d1e0bdd18de85fb417aa168d062882d0414821db8bab8c76145d923bf918d48c9cc18822104b4b8c7a3c92e31d85157a5c5c610020ba10488833bc3ada1e7504ba82cd43daa1d80ab38cd58410d60d3304758a6a415456a71844d9754294e3096d3c385c9c63b7215b9067e82f742d3215bd37185b1c615920cc90ef8951c62d120840b238c21ac1a661e1abc38dcec42d921713067682bb43dda7b31052e501c62d9209290b79827cc3be65de10699822cc2d6608eb0f0d829ac2c364780b9d8c5fb4eb621ea31eb982974163a7ee10b3199442eb6335610435949441a661e1b2a58566c615561eacb4d8c7f8413c20840b8d8c2b542d5951b1840085b24eca254d12d5887ec410e217ed0ab699ac62c9246b186ae9eac65ce608f2ad58c5b24a16215c90ee482f24143a73e10ed5951442e661d65048d952c62cc60cd2b258c2b84129144b1840885784108158b18bb885912d1630c01060887784108150b1af9882dbc113e6ad135a857cc62d9217133198833b43dda0a0f1dd09ecc67ae61dab3e8885ccc197a092b044658cc62e264e310b53833dc3dba73e10ad582eaca8a20d3304598224c2de60c4b0f7582facbda2176d0b31978c62bc60912b718c31442d194e318b6485c4cb8621ea504d28259c2e2a5cd10565834cc1966086b0b758d5843d455c31840085b242e266dd127c89cf842b561dab05d59f4447ae65451069985ccc11660cbd045e82c0c11260c1d049985bcc2f66092b047998444990209290b46855948ec20c51052089e5adba308010b6487c44152251d135a8517462e260b2b040d82e4c17860b1d06a654746fa2254510bae83074cb015ed1840085b243c320d19067b8283c12521ee50f0485712d5a31dab2a2885ccc183a092b2c0850b46e02238f31546573463e9615ab38088ee84e7c154d18b898568c3b4609930ac98285c106e4550b868c2db42fda6b51056a9fd463b56475105565bd462ada1f7111d387ab43b5647518b9982aaaf6a338cf13cb56d462fb60ca8b5a8c5fb4598d4b518f729cd463c120bc4a9a8c2a6c2b36177b04bd93542baa3167b05bd935463f0a0c24baa8c30042c2217e10420515462d92176d0489857ac17d60d33045985bcc1756095d06ae85c74143a0928bb28c5fb48f2156518f8d85a6c8ca3089b0f4d8276c10762cdd3928ca9dc3d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab0bd587eacd6720d330b99832cc2d660ba106a587cac16d6081b141f85a2c12361e730b65834b417267a590eb2879dc2e2a0985228287a8c1aa66f50a282c300c3c460cd33d3c8318c3cc61fc305bb85f943e4a1f990b62831e42d761ebb044d82a6c2cf61d7b042298b62940b16c906ae82574ff721da9141f8306c1a661733053987aac2e620a4d044e5e0162d9216a305518300ccff20d5d0ed482ea42c3a0a1d141f93fa41a660a8b0fbc59fe62e2615ab0ed582eac3f566b39069985ccc116616b305d087bac1036168b0425823cc17d616cb05c99e9643aca0d530f3b85c543c8a091304c282ddc2bc609c50f9287e642eca16c50b24831e43ae216bb0f5d8226c1536167b0ebd82114e6316cf98b898224c2ada16c90b89955e4b6f20d5d04ae876a43fa60bd3058e85c543e960acb0699832cc3f661e8b0f398241410621730adbcc76ac2f561fab0b99832cc2d6617f30b45875ac2dd616cb3d2c979e2aaf316c9050a82ea43d520d5d3358856ac1a661d73062585c243dc61dc4af3cc5c4c2e2a17d3055182d0c3f220a1d10e75e9e63c4608230669858142dca1e630b9887ddc16ee1591059287e642eca0c793bb085aece8921e78ac3cd21e4474d6879bb908200290f315ab33dc834cc12662b76a03cc5e1412897fb98b898357412ba161d1e5b5dee62e260bd3044e59ee6100216c90ad582eac2f560d330459832cc126608f30f39822c4f1721d910b54876043c420c48a2dcd82e42d920d5d1a1f876a411e608b10459859ca837316c90b8982524687e09a90f5482f34b47166b984008792412921e21218c5aae62e260b1d052682e4c3ea60aa2a15cc7cf415457cb9bc5c87924462e1672a65cc2444e9734281069b552e6dfb21f03285c512e6103a165cbc5cc20b43e6158b98fb8855b4129148b98b6485e74707d50b9ba9c910e2c17315ab0bd5834cc196609330f3995ce2ee731753184755ce62d921f31045896a643b5246b0b59cc5b24175617ab0459832cc11e61e73045885aa412914d39840e9bd42ea7365390b818297aca7379390b8182b9af27348390b81833bc3c3e1f9f0fab85db46ac27e398435829ac3cd60d33045985acc2ee609f305599f462b4737fd90b2e5a8e68e42086b05359c5641a6608b30ad5827cc14360d5d3a1cc5b242e2623a71d3b510e6b072170305c7560e62e064280b41cc7844196d48398b81877dae073089f0fcf8ee8466e64720bfecc5c543fa6089cb7ecc7ba413d215e9336c92764b7b27bd9bfc8821dab7b316c93eec87a3c109e1da7054b8b53cedb17dd9a6ec9d7643c220d16a6ecc7844194d75d9a8ec829ac116609f30f08832dc176e220aa4ecc29dc3c221e36a8ecc2004edb2428123908340411023da10b5b5db66171e158f239059b6616061e0304418297c15ce1df70fab95062a5b344b1060058b662eca1f9904625f3663c92343f04b4824a299b30d132c6c87922a9b31d63067882c4c129258d98ff585acc15e548d98600832d4175a086d054e822842f115f59b4d883002deb30937048882fdaeeb30c2d2bacc32d43be96759866482b241912168925a45ad66104e0a270b138226c3d360b9b04ed85a6c14764d59860087b2419920ac90ef8857c46a1d5959b63883002d2b34281048882e3ae2b3086b0535834cc116615ab04f997d02dcb35de90eaf5396610021619048c824046c09465984a18334af4b309650bc887de2d4b308010b6487a0413021fb1043882f742c92564104355316613b60bdb044d8566c3e3615bb1d3356166128630beb42cdd4848642705996258c602a0b3086b0535834cc116615ab355093e6614364d18bbccc5c4c3d4616a30ba98310c1aa60d5d05ee82eac16fa08b32b4c50e6611d616eb23a0834cc19660a1d288c556662e2608930f21923043d4559998af18584ad333171304358206c9a323bf305c982eacd9d209d3045982af4ad330beb0b0959a66155a1ead0460830d2b53308010b64876442d521d810f1082922853316c90b8982f4c3ad2089ca64cc5af4157a0aacaa4cc234418325fc8a24cc206c9ad17899b4b4834cc11d615eb0f5185a8c16260d13055e82df4bc316f1984799f4629e331773047995c661a666719845982eac4edd7b198b898206c87021de505c95cc663f321f44a98cc5c4c112668e8a18cc35043b017d198b6489e5c73ad6d198fb8824a29a33171306ae88adc12b96519847585bac8e820d33065987fb4103a51198bd58d1bac2331659051c82cf2fc331561127f578662e260bdd3814821ac17a66440b30cc79e43df146198b5a828c445815a1985218790c5be54a19ac2487602e4330c0f1eb990862c43316310ed850866e7c20c0ebe0cc21ac1a660a72b60cc24a411a60b690b8a550663c3e23211aa782f72f0331f130f8d85a6c11361e9b063d87eec144e1e790f298330c3bf14fe98b8982e4c1686081b0699855aaf7d321c505a256fa6153a0ca8b5f4c5ef43d054be98f898209c1a4e40e0b1f4c32cc2fd543e9865a9f7a6185a09f4aef4c2d743e261d8305c185e0c3f061fdd0bc997802b3d31f7d05ee5a7a61a1608eb38f4c56e43efa16a2b0f4c882ce28216f30fbe9f6a2ddd35ac905c953ba6100208eb0575834cc116609330b7985c2c3f9623213170856e415fa1dd93eb48d902d9d31dab392485eaae9d317330eb582d0ac9d316473c6487a6c10767250b474c5b242e261753046987a8c2dd65bc1065982b2c2f5654c90b8a55da6c79216c8b3b4c2e4c17a60a5cbdb4c5e34b642175ab5b4c27242cca0b85232454da612ea1e750f909f5a619821d80aeb4d852410016d698f5e82d0a9ad316c90b8982e4c611e0bd30fe982ea458e96969840d925a62d92171306ae82574c8d20b9336348a0fadcd3156b0475857acf7821ea2b334c5c4c19de232138a085bcc3be60d330b59823ac2bd6161b102b87a8ad8d30b6905a99a724a8d329730589591a62e260bd30ae985a8c45e60d12a434c300416ba0b5b0bad8226c15361f1b0bdd8311c14f608410f3c82cf415a2) (ReplayFast.packedGroup 6 0xb5d0f898311c104e0b3d05f18794ac96b0c7b053d8226c153617db0bad91b12e16b0b4305ee897142ad540b58ac295262fe6b156d0f1b57cd613924394b79ac2004d66a16190f0c833dc141e09b92d9add0d4aa696b358b899f4d4ba6a0a930f49904d2866b1fe505745f4d64e2e3ba0ae9adff54e4696d35859e85d0c2da575358b4a87892aa6b1713068585c2c1a6608b305d582bac1aba095d3b9c87a8a826b70110fa58332c15960d330459832cc10d641c90b8585bace3d20bdca51ac335413597235938b8357412ba1713298c91e148faa308ea61adbba42b557435868585c2c1a6608b3040d82eac15d67fb90b515c0d6bc320bdd0b518f0f410d57fd58b8989c5c1aba095d0b0e912648f0a47d5869982f4c75615bd58b89827742bba09a30ad18768c174617a304c98564c3c2e0837051b87c3c143e1d9f05ef87f7c15ba0c930b49976548daa4ed50f09825b4cca94ed58b648272412da6b550f0951b561742096d0b6496d54139242d53a2a9819410ed42d58b648784cc0ca15eb05f5821dc1a6608b304998312c17565d6904ae8297c1a3a171d04b48306415be44c9065a855bc2e4a1e89166e97d8413b55b55a92a85b22d6ab08010b64857ac3bd60beb0bf5834cc2e6608b30659824cc16d6094b066582eac15d61f0b04ae85a8c3b7215b905b485c74f2915e558b8587f2c9cab1db90adc95956a6d20800b32ac5b242bd60beb0699822cc2de667950494549563c2615eb05f5834cc116616f305d594ea2e8ab16130af5834cc12665d690fb68297ad0ab26ef166e52156100208f30b859815612921e490edc856e43e825448a7cac5b242ee615ab10b359e562d920ccb05d582bac1aba16a30f5182ea4b3521714a1cad4614da497d95868e82ba2bb2b164f38b2821dc194a7bd904b69e6528b2b78c915845e656882a5115394a87e54e4a217db041d9d48411361e9b0f6785aec2d361647063c821e411325f150ad78299453897295a78a8584aa52b3e712f529959416b64321063c821e411361ecf0497833643e3668450ab785b94be2a15af053285c54675a1dc4af8ac3004729a0b5ca78ac5b242bd60beb0bf5834cc11660cb3049985bcc2b960bab0575820ac1aba095d0f5182fb410863b3f053485c74ceca0adf0ec299394e82971158b168a39aa22b0c193db2829a42c2615eb05f585fac1a6608b306598572c17560aeb04158357412ba1ea305f685c7410860adf0ec29b794e82b0a5f0b1687db451cd4415bdb2829a4e3ca0c1928f2834cc2b961d850b0982fac2fd608b3065982eac15d6082b06ae825743d460bed0b8e8210c15be6de5052f8ac243eda78c8b6f2c79d412ea08b5066a85c343f820b5f17699a7967ce20a2d3db45c7963b0a61e4a8f2c57ac2c2561e58b09857ac17d617eb0699822cc196609330ae582eac15d6082b06ae825743d460bed0b8e8210c15be676532728297c56121f6d32745939610027d65063a833542e1a0941060c82d7c450a0a2d1f3887f042eb62ed3054d8581c2f19676584008588411697b658b09857ac17d60d33045985bcc17566b48a1b2d2f2418017d65bf0c82002bacb0b5d2f529959464e65565b08c821e2cacb16bb04dd8226c3d3617db0fad96b02e2cb4d393032545962d925a65049485bcc13e60d330459829cc2ee61f33045899ae4f1715a658b649719412ba50290bd5859a419661e733c5c571962d9209690eb49f2e2e8cb15ab05d5834cc116609330b799bc62d0cb16c905b4879a4a0515065993a82002c0cb08010b6485db43c266c490af582fac3fd60d33045985acc126616f3044587a2c16d60ccb057582bcc4e4216a30f5182da42e3a09690eb48208c2e2a1e490b24859043b020a210f02875e414f15ea586238591c9d4b089b0f4d82d6c10765ac0a352c78b495497aa58afe83092b54b0c9d0f295aa9613a60d12a552c30043b0a0d1115848311c2c8e0947044d87a6c17360b5b041d8766c589658a585d88ef04864948a585ad8f22c113608070506502961802158505d8876c41aa20c31042055c96c58a1ec8b392c2b942e2947258f16827d42bf60bfb044d87a6c2fb61f5b3b6050c9616a20840be92c58c419515d25bee287b22da4b171324c29a492ea4b0c0105ae8c9cc10f27925862c8216462996925b0e294f149449712585ae8588c2c5a5145065a857ec3ff6089b05cd8341c3b8e1dbb0566821e417fa0a22a512c8e9c6d5e15ab0ed582eac1a661733045985bcc3e560aab0ad9823cc1a5a78c4ac12c7b2416ba1f130b11858b4a28a15fb044d85f6c150e09870ee39eb1419520b2d054e82eb43bfa0c3305115cf1616a24448a9e2c200412021f013ce25f7162bf60bfb044d87a6c2fb61f5b06548b12cc43179c591d382eac116615b3047982b84b17161c58400936142c321e1911d382eac1166170b3362c7c0c3d7146c5962598ea2f58b1ec90bed8341c19520a9d0b1885732c58b17db0683832a42c620a9d0b66533162b321d80ba62c34cc2e661d8b0425901e2f18b08010ab6820743ee27d19335885ab412820c21057057d1616ba093d069e8305c3fae6e58b3a2cd1cc3be9474585b985c22f68b16c90b899f51412ba0d5d3c4c87f4c17522df4bea2c5c4c2b560bab0bd5834cc11660cb3043582fac2dd6356106898274c2d4551458b1695d62c28b15fb0ffd8226c17361f1b0623876ecd08956458ad582eac1a6608b30eb9856cc11e61709057087922c48b779905c9509162b5617ab0699832cc2b960c2b059585bacd0f20aa306a187fd2d08b0c0105ae8761464e66045843c828e418727280afc2c206c14360d33045987e2c17166740a3c2c5c4c1726081b050d834cc116608eb05358e3ccd3d21ea33ad49c0a29b0b72a111d35d6163b120ca8aac2c7b242fb60b3b0574832a2b30b0aa304be87a8a930b15a305d1934e2a30b08012c3c828642c321e19048c83464134e0897057b8343c161e170f0f80833743dba4c850fb085ae42e1608b305d588e9a990b0a77367c855b4b78217133c02928142b56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb92b8cec798c1725519d8f4482f6c2b3615bb043c831e418720a39284682102cd3b45b928b251a762e061e1ebd4ec29dc1a224838b54ec297c1a22164eb94ec2db4d471529d8b6483074143a7c9db814972763e3a0928b64ec5b242e261e290f52826942b4a1da504b38759c18ae0cf705b78207c3b920829054985cbc95da6b1d0b8187c0c19de1e8f068892232d63b23e12b7687ce4eada0cb73bf694ab41832551d067782444f839551d8eb69ceb4b43a5d692f2a822cc15d616a3230e834cc10d60bdd05be85df41a261e750bf5832cc1055461d868582f2c9ca95a1d849982acc1a6616b30475857ac3cd6250cbe0ec5ed4c03a701d0b36881cc3d122cdd0ff18276c1136167b05bd9b322e03b73ad200e8573ac03b0cd911be5007678260bdd0435834cc2bd6430cbbf6c3004179a17cd0fe6827bc2dde0cef04888306441a2711505ad85d6c3eb6166d044d82a6c3d361f1b0bed8216c3bb62edd1ce2875c411320c990fa48353c1512650d0420858d42f8156ed8f4792234d5da1fcd0688833bad5db4aad341c52bb616ba0c0335b6951b419b215fd11f0954b4955a0cb73fb687a3c2b9e70ed15848311c8ca21646b876c33bc3ada4f0d0b7494eb2fedb16230f9c8306446fa098304638226c19760c47123e82ce2d6db17cd0fe693a342dde0cef0f4785a14eada0cb70488945b2eadb15e90bb69c0443e960ccb2cb6c34cc1166093338b6ce33c90a9516d86008306441a20b5b0bad87d6c11360a9b0f4d87c6c2fb6085b0eed90d94a71a1f75044c832641a9e2edd0468875c42f8253c90fa4551b6b45a1f15054a87f942b9e0c852a9692ab4196e69ad0677875b4a75a52ad1e099ceb417ba33350f3585b642d6626090559975a2e75b099916e254eb63d1e2af531c6877a4e0224f0d0fa58332c1a6608b3049987f2ce1ea5654b4d6c5ed4d55a1e8f15848311c2c8e0947044d87a6c173609db0b5d820ec3b36538d044c85ee2d55b52ad395652ab62bd2710cb956c7e24b95952ad8ef49c044b2ea6da90fa5572b6aca21ec925968226c1ab617db0bdd859ec16f60ca90f3c87e14f65a162505449ccb42eb61f5b054d87a6c14f61ddb369694e32f65b0b5d0f7e87db440e54b2d84ed8b372e65b0c0104208a2342d620bb10b16824c2da5b0899064c91ad41a9d552d85d09c4b4d09a1e8f2cba857a412220cb6b896c33bc3ada7e4d065b9a0e416ba16232fac87c6c113608c704c185f742b055a2d85ae8588cbc9a1e8f0b429a0b4174259750af4832dc12225f5932a687c6c2fba089b04638260ad05b0b5d366685ed4d79a70112cba87d2c1a66093311878e33c196e0c1926e687db43dfa2cb2b5e6c2d742dd215e90ef4832dc9b9a1efd3566859b440e54dcdaea88226c16b609db20e697b343fb6083b054d87a6c2ef61e7b26a8507361936535104cd57b361802436529c682bd419321db105d88353c53627aa0b566c2d7415c61efd06898cdb42bd60beb0b9e8a242d99b0c010f6482d742c460cef0eb69f934196e714d0b74995342fba087d0fde8260c118e0cc70b638226c1536159b0f8d85f6c2cf60b7b042d82f6c3f0a35ed04128222415120d4906548210412a217c0b2a6c2d742c46158319b68231c3dfa6a70b8a6dc044b2ea1f4b24a4975a2fc9b15e9288657936f49a23e13d469c1342dd272513886832daf49b0ba13426833bc3ada68390af494b641936099b054d8566c2ef6097b0fc283094104a0ae3050493362d09b2b0918b29d542e09b23e13d469f6342f72089931c68ac24188e0947044d82e6c13b61d9b29c6832dc2bd2176d3f0654e366f9a4364b1c6c33bc3ada39c4bec6c2d742c4616bb05dd8226c2f36167b05bd8311cbaa21ec70fc28ac243dfa08250b4185cf4411a1e89065b53a363b9a17cd0fe685bbc954a0ceebd46c2d742c4617db0fed820ec11360a9b0f4d85aec118e177b0f3d8591c2f721f851584821f4184a1efd0b4152236bfea7d0d29865423618020b5d0f2c85704167a3b690fa453c363ada1703380887d2c19960d330459947d417d61563058954c3658960d31157a50c363ac60b12be86de834196e15e916259a83447c2710cb286c30043d920d510ba88210413120ca8b886c5db4a21b7e0d3086cd58469e67010bf06dc044411a0ccb0565822cc19660beb0b7588162f41b72512e069a836179a17cd0416827bc2dde65653e06d2fd410f15c0d91f09a0343e36089b0b5d821e4a9ea172f3ffa9cfd2d01b700d342a856eae01b08791d3385cbc83ea7ff58ef492fd2bfeb0c0105ae85f6c1076089b0f4d85aec2d3616473022831e297eb0cd931205cfd616ba41f50f8d8766c11360b9b0b5d8251c10f215cf066c828e4167a173d28fa834cc3e967010a8fac21ac7dea3a68a0fadc0443e9608cb0565834cc2e660cb304358212c2dd635610b5187db486ca0bdb0acd856ec18f208990ae7879143b862a18aa7ac2d7418f208791d338596414722964a47ac33445ccd70f5a8329f59480a20cb6a07ac5b243d520b64afbac5c4c9aea08933bcc9a3a48e8167758b899de64d3320b9305218270ce06973758ad585eac1a660cb30b7585a8cd3321ea2a6bac5c4cf1323d1737349f514ddd17975be6c85b22b2eb096d379a5a5d63e2608272d529ba02a2eb1e2505c48210282eb0b8905f882102bceb09db0aed8226c1536167b0ebd92f828ceb0b5d0f898218ce4ea16dea53ac9a3c2e2572758f44832d410da09870ac38226c153609db064d8e19cceb164758ac2824448e4978758b4487682b0eb09c30b71820ca90eb0bc30b515c1d6180232810f64581d6180217db041d8226c3d360b5b0b4d876c4cf6b0a31042051ed618d20ad3056156ed618021e9d0f8d8296c130e0847042085a2418da1da1051885a72eb6b0c010f8d8261c108216890436566d613e25470b4dac594cbe8949b58edc856e413321e991f51506d63d920b5b0bad8226c153617db053d8d194195146b58ac285d443df15ab585ae82a1c130e0c4705969fc8410d942b5854d98382f96b) (ReplayFast.packedGroup 6 0x98b0525827ac1716161b279182e4c3da617c30ef28574c163a5b83055185c541226171f05d08210c1a861d7905328318c196a0d1f236196704170a0c2d066c87f642da20bc505049228c2bea16353c518226c3c4e16d30f298309c144e0a9b0f4d8596c2d367848bc51c30043e360a5b3c245228e3e2615fb0efd8226c153608272f91c249c2da61e52a791c5c4c1126156505a985c54122616e50af15ac8e8d02356104359c5641a661f4b35115f48e2d921f1d3dc15b48e2d92356105018240cbb3a5c9d38ac5e48e2d921713385e8addc12661f330699822cc3e9615ab04f98286c1aba095d351182e4c3e3a518504945a88e2d9217130b0e9b062a44708010ac08586412320d1904d385c3c12021f01066e87b74b1867ac3381187614df857023859287c943eee0b772f6885994b1616fc38b899fb0c112670c30f3b9cf0c3d0a0b232dc185c0c15c173c3869885c0c3bee0ae1068896e0c1292752121908788c58962b9d0bfb8307483861fc304068c3cceeba0c50a0e1d46c410457ec38b8982e4c1a62170305709c7f42f861576a361c779412097ac38b8998b0c172615773961c32142f8616a2b161c5c4c112678c2be61c31ec14f6089b054d87c6c188e1ebb296c9d492f187674305895630e18060d2d23a19430ae1870a852c2c5430e1a260b1333a19fd0e2e26089304e985a8c11460a8505a159d0ec6861712a3a1c5fb42e260d3121a192d0e1a260b1304e998d0e2cc60b92a1a1c5c4cb70616a331a082b842c2a0b93041987b8ce2867e4333b282b5418e971438b64827242e121f7133585f90e2d920929056a9300ce3620c750426821242ed17a438b6485c4c12660b330f99834cc2e6608b305e5856ac2ad608eb0ee5827cc14360d5d04ae8228c2ea60b930f8e82c7412520a1d05a185d742d7a6765063a5de0e10021e5504aa831d28f075f350b645ee0e872a0928adc1da574bc7a49bd3ec18787c3bee6cbd2a3e5f60ef3060a190afb991f489fa15ab0699821acf9f97983bc418300c2d4608a3064287a142c2a1577274182f3c89fa647ca741c56ac17560d33045987ecc18560b2b043582c6c11e61e4931be82f3c1002647d25be87fd4129a0d4d0b9085c7494f978838400834c49ffa16550f2a825541aaa1ddd047382d5c3ede0c9f0f4f8567c1a0208812e018563c1a2249031c77856ac17560d33045987ecc165608f30b26825343c92171d276e95914190a7d7ca481c5c7c880651038ad5876ac17560d330b99822cc2f66092b0479825243c920cf10fb8822bc68024c030f92878241a3e79dd0fd75700e2d0a1f030b515300e2fda0c8d04468350c18a144038b6485c4c1aba095d29fe825243c92797504b490d242ba60cad048953ff6100271fd04ae913f4c8fa1e19068c87c04c7fa1e4929fecf3bc2ee563fd8b64825a42d9223a7049487bccfb3a17130f7990d242e6615d30fe98292c3b8971fd8400856ac17560d33045985bcc3d16086b0479825243c927cfd0f0c824642d921f7104949a1942cd21f050abb5f3f66ac250bd045182c4ccd7a0abd0b7182f7289fb0d5d04ae85c74163a283f069985dcc3c9279750f79857cc3be6533d0b99832cc2d6608730b95858ac2c367f3ca5bec290c857a594105ee58df610021e21276e5f5f62b560bab0fd5834cc116616b30fd982cac103608f30b65825342c9a6ab90f2485c542dca4edcaf3ec2074dcfb1f710b56539f6100216190f0c829dc2d0a16b8bd3ede974caca77bd3b2e529f6100216c90ad582eac1a6608b3049985bcc11e637fb0ec0551f63bee647d8b899aef42b560d3304358206c6ac250bd045182c4c157a0d5337dec2f749f7b16e305c95def6128e5ea505cd8766ca5b17bbdb05e932f4e2b16bbd86ae82574e67a17132ade9e5d42ee60d3304358a0fc2ba650bcaadec5c4c13e6434904598574c14d650bca4dec57ace21250dca8dec5c4c2b560bab0699822cc10360beb05c98574c1a2566bd8b89856ac17560d3304598206c17d60b9306a999702857b171330f08790c98696cbdba328e3ba997b1685305e89c5c10d60a6b0699822cc2ee609f33cba5c2f63d0a669ca85ecd5841a2560bd8b428e3ccb2e97f3d840085c4c163a61e105c987fd42ea6094d055187884190a1e8505e85ccf6d7ba16c8a99ec20042e2616f30f79877cc1a6617330b5985dcc2b561dcb0b0d879241aba17210f9a85cd42afa0b1d3f008228abc7b0801301e85bcc3de609f3069985ccc1166177305e5856ac3b961f3304a487924cdba0d5d3c1e9a8e412ea1e75046085c843b01783d840087c043dba38ef045a822b414e9603d840091374cdba56dd0f8087b7487ba47dd3dee59f762d0a595ca3eed3c6453ad7bdd8b64824a4d7bb4f9504b4834cc3c926719047950f7612ba50290ad5834cc3f6615cb061582cac2e0659dcbceec7614bac959dd84ba879d42d4608a3064287a14116a4edd06a6878343fe94edd8b64859a417a156ddad6e99372cdbb08010f2a8255414e95add8b899a8e412ea16a3045182a142d7a746506ae9e5d42e1a17533a7487dcac9bb746504ae513763f96082b0459832cc17560cf3272e5437617d61feb045985acc17560af3272e53d7619e21648bbaec5b24143a16a9054651d7614d20928bdaec20ecea421e9b0b238ac22e6bb1f2d063a54d76bad2795cb1aec2e142b89435db1d4823442c621e79383a8a9cc11ca46b5046187d62f2bb1fcd2caec220cb2e9695d847582bac2dd60d330459832cc2de608f30bd593976f2ea095cbb2ed1a943e4a665d843c97c5418f17a5d8f8d93a942d356a5d8ad59d1941a6609331c6758976125215e50b8a5f17617f64b111f385b17611d60aeb0699822cc126616f3047996176719e7d18b42ec328c11d6596d0575541761802565128ce8b372ff3b0a410f2857e76100216c90b4087c4411220bdd3e0c85cc2f73b089f1dd08cdcc17b94b9d8bc283512e73b1713044987f4c6eea308ebecec5ccc8e895d9d8b8982f7410d60a6b0699822cc2b560a1b06ae85874f68a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x648b04a1855943fda0aa3066987f0c2ec60b992a095922e2e26545105c98788c163a164ca445c77a49981708bb58585b22a1171e2d14735822e2d921713328c87a8c2d46610b04a182f0c1726081b0699856acd6170d5d04ae8207449e5530b868982c4c861709630b319bef2ba170c990b225b42e1aba095d0ff69d142aa171ec905168f9c4ede60d290fa89102a92170d5d0ff6820746e1d610b8f518250c9bc17e0bac5283002bc1709430ab282be29c1716e53c285d82e18021ec90694858c4153a558539e287ac294175ae304005c82e18020c4704a38226c173615fb0ecd88a2c13e9740b84b28819aa81715850ba89102e17621f5b0f4d8776c15920cc90b449ec4ac0171f512b605002e113609fabff9c7a8c2c861ea30b518250c178615c3381451fce196a6b7304fa56fce3d9a1fbd1a0c52fce180267733ef954fce180246191f57877d2fbe708410f8d99d1416ba1623064d82a6c160e0bc7056685bf4144549f3966e87a2413b664a10bd6507ce18021f1b06838cd6adde70afb05938b3caede71ec905ad87d6c11361e9b0bed8776c6cbd4af3860087b2416ba6b7306648276c11361f1b052d85f6c10820ca904da830c413ea1da10fde857f466d950f385a892294176140f38afd82fec11361e9b0f8d85f6c3eb67132b3b9c78b42c6a0b512db9da44c17616b738f64857ec2ff6089b0acd85f6c17b6365eaeb9c20043b02348506705d5ce12da4192aab9da2cc9ba56573860087b243e3617db059d8261c3f8e0841065482a74f6920c6d060a87f941025767385ae87c4c2c461e8319b68231c3f460863044d9d6d2a4e70c0105ae8588c13b6089b0f8d8296c100e0d070ee382104181a16890518876847ab616cd0afe8327414457fb3a55982d72bf677bb3044d8201c181a572504a8827c49f917bb3860082d6c2bf60bb104e0827d2a7670c0105ae87c6c100e0d0705438261c3f8e38d7042083034165a0c9d0b44828c47ab6086d0b7e8204a836708210bb45face18020b5d1fa0821042d120a311f49857f473257ab3865291652b5670807060695c929567087d0fde85f02a5671e53064e8778c18461632ae59c300410827075064d858c4153a4ba0a259c30043e36489338595a2ce1742597534ac5c2ce18021ec905ae87c6c14b617db04c38311c10820ca9059e878c4153a1da10bfe831b2966716893b095ccce2b3617fb28a258cce18025145065a857ec2ff65825044d8566c3e360bdb0420964ce13e20ac8b499c28c43d6149338ec29c04ae2671ec905d890294d08141338623876ec18020b5d043c9e49418f156338f5198a4c2d45463385d8876c412a267b4b519c8c5c15d54a338b899424c19ba54330bd59b3a4196608930b75900cc3d45543386ae994643fda1ea30b5193fa42e26089305e99b3a412b940338b8993fa42ea60d5327e9c3574a8d20baaabe9c2fac162567d3abe487d228fa70c191a805ef4e10021731045882084106173d3aee982002a7a708eb0b75834cc19665118aee9c5cc4ff3a1f30a6e9c2e84b2ea74b8aae9c20042d921fb10438831c414e217d7061b85f243d2e6ed3068b857a4bd256ed3b16982294bb260b97068a8799483266e6939ba834cc12ba081b306958b4e1832158533a9823ac19d616eb069985ccc1966081b055585eacfea660d30ff68598c3d5960d38b89991a417257f5384ae829741a2a17ed066b8234488a567538b8987a8c2d464d530435829ac1a6608b30ad59e94c143617ed0f2199da29aa7171338a98790c3ea60cd73d29823441a66081b22295c54ecca6081b060d834cc2e6615ab26c987aac2fda211138895994e2e26745305c95e94e2e260cab04759364c3d461fed06a987ab284a70bc304e182f74ceca09d5063a5d14ee5861596aa29c5a8c6c7e77b8a229cbb74172e17653fc987fb42cc61ead05899014e5f6a0aaabfc9c5c4c17261ed32bc99e064beb157938f8999d64d6b209db0aed8794c11360a9b066185eec14f61e790efc5764e114a73a8b6c9dbba42bd54d938655855ac11d61ea328c982d0af3271dab39ba85ccc3fda16632cd85464e157a16bd04d65064e2fda5c9306ae57a4e2c921773047982bcc1a6608b30b59821ac10360aeb0ff58d15ae52756132e499ad42c5275a190b8950a4eb2261ea2be49c78743ca55c938b89856ac2f560d330659821ac103616eb0f51968642d4548938eda82102e127096d2849d024c2fda5612a049c35748e8215ab0f5185a8c1a66086b040d99dd28e2708690bc65ec4e18021ec905d88fd0416b60841044d827c4b6a17d13acba879b4a6ba09330f999e90c1a6608b30ad593e62b2274a750b515a44e3eb634c104fa5c44eef720a5ca889c32d4f8ba09f4a089c5c4cdcd20d5305895b84e3b7261e919d35d84e19127074ab09d35d4beea53192d405e84e3e660a6b31f15a84e3e06176d05895c84e2e2615eb0ef5834cc2e66081b048d82e4ce8271565232c5504e2b561dab069985ccc1116168b0b3c9c30ae0270ca53ff15404e2e266a23369182e4affc70c19388a57f8e2ac63364b7f1c5a8c9fc716eb10b994082afc716c91ab08280c120671590b8e82c741252161d381458f8e71e656e2a1f1c5db46ac20a0304818257414d670290459827ccfa4579e38b89856ac2f560d330659821ac10367b190b7582e4c3afa17c3215c82f72adc738cf2cba59b8e16ba1f130f1e9a6d2b5c708210be85ab8e167a1e53061192fa2a5c717130b79877cc1a6616b304758586c91c574e38b89856ac2f560d3306598206c2dd648e3b96182e4ae1c716c90b898285414ca09650457824a4611e0a6904e8825a42e3a1f1d2e32834cc2e3e0b9305d0829cc2ee608eb0af5832d4183617310b2485ccc2b2217790abc821443ae2098b05518347c195a1e050f61830b412260cd905719298c2cb20a350fdc98c442be94a638f6482d74cfc2089b0b1d8d5cc19521fdb041d82a6c3d3617470b238200c16795863860085c4c3e2616f30f79827cc3be60d330b99822cc2d661f4b0475857ac1216) (ReplayFast.packedGroup 6 0x65bb064285f3aa0f70bdd2c3a82e4a80f77029047e831d2bf777be905895beee2bd60beb0699822cc2de60bab38455eeee3b9a0bcd0be687f343e3e0b1f048f87db4183276bb04fa87654ba4a1f512db9596ee596e70931ab0821ac14d60d33045987d2c2b5609f3050d825b4dd777159280983572ed771ec93ef4830b43bf617fb35b982a6c2b36160705ed82b24447e08690ac6572ee174267c8b65dc229ce1254cbb8b8996cec1aba095d323493cec1a6608eb0af587a8c2d460d1305898354c16fa0abd381a53cee2e26086b040d82e4c16a632f33bcc56cee2e2615ab0bd59f5141a660cb304358206c2dd66244b69ddff6cfc763ba105d585eac11660cb305f585bac1a260b130b5182df412c67b9cbf1dc20042d92171320c9968ec3f620a710be49e64cc4755a3b8b6485c4ce1261fc9381d988ee1aba095d0ff6991a41726081b060d834cc2e6608eb373487aac2d467ff33bdc5c0ee1756737504598598cafa57fdb8b6487c0c6ac2090305018769c109e0a970435829ace2b20d330459856ac13e60d5d040e87fb4f9396ddb840082414160a09210fec5976e2b0a0d4f0ae78f04c17ba16430b4c8bd62a3b7220b04899076e513216f2bf6dc25b446c95edb8bf6835743b5617330ab9824ac15560c8d0b5687e443de14adb86ae94a7412b952db8ff68207417260be504945736e3d921eb11ab99f492e9b71f6d28a25536e89b664db8bf69860289b717cd3ab95e36e2c46093b0f038571c18d21e1d0b6192fa4119a1d8cafadc2d742bfa1efd0f125dd6e18021ec925528ac243cbe0c470b238251c11361e9b05cd82d6c10761d9b0ed882ec41462163114fa5956e2eba16430af185f0c1945695b85ae8761469022b092ab25856e3b860c05040282f742d3208f9173e87ae2acb70a310b1892d228cb70b9305ee85f0c2c860ca2a52dc5b242e2616e5056c90a6cef360d33049987a2c3b160c4b040d9bfac170a77eb0b85822cc1996171504b28559412520b930b3485f0c2e09779b868587d2c11d6529b0f5c5ee6e3e2608e5052a820543cf21e5306618a9ca87370c23059e5f66ea69215f4aecdc22ec18f6435ca6cdc5eec3f76089b0f4d82d6c2d3668b118c05a66e2d920d0b0f85834cc196616f30ff9833cc1252469b0f04876743c91669b8f729e1428d371ee50f0485da2b53717511a7282ec295370a2d19ce5ca6e993651eaa94dc5c542aca5a1aa14dc2b64c4357c9b8ab69b174dc36789aa64dc7b2418f664b5044d858c4b6a1789bb68d82004813638cf2670856e415324548a04dc5c4c12661f330559834cc116616b30fa58786c14361e6b0b8a8779417261fed04a18328c19a61dc338f05b46e2e2615652d0d87ae499c21ed90f9982acc116616b3050d879ac17260bdd0be18590cd0b96e1b868587c2c1a660cb3049985bcc19e6585cad0dc5a6416f23e0b06515c86e2b724a0b0f025886e2de61ef304f9834cc2e6608b306858292c3e660b8b05c29dfaab0370801040d8286cbf0a0d33045985bc41a161f33250c5bfae3b160c4b31ae5dfae100215b92f2485714bad20c212eb95afae3f9a79eb3e895cfae10020c990f5c961243b721d810b2082904ba161f790bc282b642cf179eb8fe68d7bca6b969eb85d082444f2ba0bf6a8f5c23443df161eb85b8824a283d716e5056c897cabdd716c90b8987a94134a15a50ed28772410520a93157a5abae71e67bbd0f3594bae654638ceb175d514c12b942eb852f87f34b7a95cebb3b994fcad9d71ec90ed882d6c113617db2df495612f1d70b5d0f89878f4127a0d3d0ec182e0c2f061f83040b8305c3fae0d0f0bf787f742f2620c7337156daed29615e926b585a143d0a0b232dc182b84136657190ad9535aec4d65e6b0f818563c3e4a0b25045787ebc19e21d630f04826b42c9264490555579ae2d92506b11d38fb3c12ba092927d590d24e73a1f0305328563c3e4a08aeb135c7c0cca3230ef0ac792caca0d63ecf13b7825741a664fab04d9857acc7560ae12201541ae2b561dab069985ccc68020aab2f3e53eae2d9217131f6789dbc1aba6b5111d3834cc125248a105e990d22c75716c90b899da2c2e3e0cb53b9589dbc1aba095d35a888e9c1a660bed068e8347c125217730af587bcc869217330fe99ce7417a615d304398262c18ca0a6505518244c115e17790ebc832b42e627bd30b2485b44120a586305048761419b21695062a821e42d761ebb044d82a6cab0a78a3042d923d2ee5715ab0ed5834cc2e6634010bf985e44539d4b2b8b6485c4c13924c2b06ae856ac3b561fab069985ccc2d661ff304458206c1636160b0b458252c155616cb055685ab42cc60c130eb192d2c611e0b9305cc9699417ca08490b8a820cc2ed240f50f1185f0c16621679067c530ae2e260bed0bf687fb41a3e4b4b3ae5856ac3b560bab0fd5834cc2e6608b30b598206c2f66094b047985b2c17260be50b8a90f2c2d9273d305b2859a49eb943cb85e7827442f8617310bbc82a8aeb9716c90b898fb3c4ede095d0699834743e3a1d6905b4825a4176617730fa5857ac1726173139e985c542c920c1b0b0d829942ef21579065685ccc2d6608af05518244c1316176b0ef987b0c15c608230f029c38c3b0a0cd9062a82a5410f216bb0f5d8226c15364be933f08351c146a16590ba18238c2cf94b4bbea589dbc1a6609b3057093e52fa9715ab05d5834cc11660b2b040d856ccc9160ae1288185c7ad29716b72d489052c3e061d850ac75052ef09616e90f74827a43bd20b1511058d0043de60d330b9982ecc3c56172b0fb69c454a116171f068f9a1241a861e230628859342b3a0c8cbc25c7c0c2b1e0c190fb6941743f5e7f8b064282f3aff17418b0ad5876ac3f560d330b9985acc10361573055585b2ccb16174f3f4585ab4155a1d7106318758c159208af0bb2979d2cb1717133f4585ab4155a16630eb182e4c3de209e538a45062e1aba7e8b8bf69422c1a3d6e8b8bda91a729d17081d18475da2e7d9e15ab0ed5834cc2e660b2b040d8582c1236))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b057587a8c2d463bf3314987a5cca8e0cd6ab6bc344c1626096305ee87db413c667593d59931643f2d62d784d9856cc3b660d330459832cc10360aeb0bf58d15a89af16c90b8987ce4cf2e79570b52856943b4a1d67062b8595c2dee176f0ef785fbc183e0a930f49832dccbb65a5704889f59c114a17250b9782ebc3ac639c539d682c4c117257470af55e55e596e42e70bd88229c3e2e0a5706ab8575c1a2e15eb05f5834cc1166081b057587db477e655d2ad2bc5b242e2616a50ad2876943ace0c570b2b85bdc2ede1def0bf78307c15261e93065b9976c12227d67045285c942e5e0baf1ce29ceb43d3249b51f5195d1c1a156797840085b242e26086b06359af9c1a6617330b52856943b4a1d67062b8595c2dee176f0ef785fbc183e0a930f49832dc1a1608eb0af5821cc131609110b5182c4c3ac6172f04529f59c2b0a15cf06a787f0ce43678670b6c971243b717c97a40b9a25c10d66be706998259c18ae09b3358b9dc5ca1cd689784009645c2fd640e70659876ccee2e160105809c05c11c17717840092f9cd62e2cb70f0085c0411c16b178b6485c4c2d4a15a50ed28759c18ae16570b7b85dbc3bde17ef060f82a4cd02e0cb6ac8bc5b242e260d1305898598c12c60bdd05be85b8c11fa16a3047582bac1a6608b3040d87f2c17261e750b52856943b4a09670eb38315c2cae16f70bb7877bc2fde0c1f065b92f9cd02f75c70f475205e15ce79e6b80bc5b2497ce162935f390b9c2bd60beb0699822cc10360aeb0f5185a8c94ea1fa6b5f3d779c2e254be78b6485c4cf3ce5d692cf3828a4bbcf086b0535834cc116608eb0af58286ce6f579e78fab999a2b3cf16c90b89975a4145252472173857ac17d617eb0699822cc196615cb0b558206c15d6082b0b519094c172654530ff68297285cf1713068982c4c2cc6096305ee85b8c16fa0b933b709700ab1cf09332d0e9239e1a66096325d45439e96ce57672073c2fac2fd608b3065982bac105639b0abb3c344c1626096305ee82df49dd25c02a5b3c21ac3cd60d330b5982acc8c397d678bda98074974e0d4f3e339599c10d60c6b069985ccc1a1608eb0af59a7a4149609eb0edc87a8c1a261ebd054c91e9aaccf7c2705f585fac11660cb3057587c2c3d4616a30adc8590cb3d17c67bc339f09c17d608b3057587a8c2d46164316785e19e10d60c6b069985ccc151608eb0af58292c13d61ea30b518344c2c860b7d3dd391e9e474615e2bdd3c20043c820a410fbc52e9e10020979269395a9c10d6166b0f35834cc196616b305058342c195608eb0af59b9a411560ab30f5182c4c2fda0a430eb19d9242faa16411d2e55a9ef84e15eb0ef582fac2fd60d330b99822cc1966093306258582c3ad60aeb0f8587a8c2d467f27052182f7416fa1f7d0ee297924175e764906229b272fe4f0c0105ae85bbc16862b9d0b9e87af416b65849044d975cc3e360a5b062383104167a084114d8856d4f0e94d27a91385bbc573a0b5b0fad8226c3d361f1b0bed8776cb44e1deb05f585fac2e6608b30659875ac15d61f0b0f519b5a43b715a27858987db43ac64d590b975489e2fda60273a139f09e16261f6d04b18cd1440e5742785f585fac11660cb3057587c2c3d4616a30adc8290cb3d160278400821ac2cd61e6b0699832cc2d660a0b0685832ac11d615eb045582acc3b721ea3058987af43ac6764920a487d0474b975c78f9c9a0e4194a1d85157a87db461263bf93e065c71e2d9217132b2385a943d4a09a50ad28259c3ace0c570b2b85bdc2ede1def0bf78307cf98e0cb711f094432858f0cf1176e5f31e3f1278c733a382e84c98e168522635931eb2ea44c7b41c87a3af18f0ca5045285c943d1e172f05d785a14b2ea73ad1ce29c04411721f4b2ba3c34cc4ec96747a5a387eac2d6616cb11f09c042968f7edb0b779151c110a0a850b4287a141a9e1e8f060c97bacca8f46a52d505151e4eea0d3304359c04419960acb0459832cc17d616eb068982c4c2d460b7d21fd5591ed08e7247265d5191e3e260c272f915691ef5662b09143a9c942e48f0c850acb5491e2e2615ab05d5834cc1166086b040d82c6c17d60b130b318258ca37a507ab423c20042d9270070b8887c4411220a910f9387a9c2ace1f670bf38205c2c2e1601058087f24d40e1ee72343932ecb30e15ab0ed582eac2f560d330b99822cc1966086b233d5661e2e260d5d04ae87fb4163a45d105c9834cc1436156b0475857ac11660a6b237d51a1e2bce4cbb0b8982214150a16850f4285e9c3b4e0a2d288398c1c1a6615cb0b55821ac10364507268c8357412ba1fed044e8574c1a261deb05f585fac2e6608b30659875ac15d6082b045182d0c2eba09d5045a831d2c60f171305e5856ac2bd60d5d04ae82c4c1a261fed3b3d5141e3b560bab0bd585ccc11660cb33d3d5441e15ce46a506889a16495221f2506338758ca9b20b13057085fac19661db2b503c5c4c2fda7edb32c0856ac3b560bab069985ccc1166086b040d824ac17d66fe10589942f41aa64fbcb803c5c4cc5f665193efd9136cfdb616150ad582eaca37a0d3304599c56410360b1b05f582e4c1626587521fdc258c17b97dfbbcfd856ac3b560bab069985ccc1166086b3b7d5e7ee1aba095d040e9f3ec611e0a1b0699822cc2ad615eb053591beca12576fb840d875ac17d64a7aa37dc2a14162650bd04b182f74168652fb85be8228ac5f716630ff693f4af9f7171305c98574c1a2651bd0af5835741a664e8abc7dc32142aed58fb840d8586c1a6616b30ad5877cce11540fb8ff6835742b561dab069985ccc3e56086b05558246c1a5a0bdd264c8ccfae6f74b430b5154dee2e2608930b3196662faf7098b0f5585dac8532757b8f028208aaaf7171328de82e4c1aba6969060d834cc2e660bcb0af58772c162608b539ae5b9ee13e60a1b24855d9ee12c61f2d0ae9901ea8cf7081b3d3dc75ac17d616eb253dc5c4ca17a0b130b318258cfe860b92ae3dc300416ba16550baa87d5411aa1f6706ab827dcf776) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f50fc556bbe2dca78510fa58332c1a6608b304358206c17d6356135db533be2e2616af27a7829bc2dca56af3957563be2d7609bb044d87a6c3e3617db0fad9843afedf0c0138e782d72dedf1e5f2eb7831bcc28a0c0105ae832d4a2de15f5043c831e414720bc1053e9063c16795d6fb2b7919bc2b6e756f86789dabcf4dd656f865a9dabca2de0879066c9cabc2dca082ea8b7c30042d7609bb044d87a6c3e3617db2d5987d6c58964632a337c7db4e0257a6f840085b243ac6692f04899a33c2c9209490ef5822cc18421e090b99827ccea5e09290425879042cca0b44a437c2d74156a16b5059e9e8bc58e60c46afd7c762c18960b8505e25debe2d920d13285e8240c1a46086b0635829ace0520d330b99822cc3e96171b04f985c54106609652e4e596be100215eb0ef5834cc2e6609330f95821ac15561d81069682f7411e2096304d65dabe2e2656af8f718278c17267029050d8258c955f08b334675cabec95e0d330af5942f418d6166b0b99832cc1496178b3c57592be3b160c4b3c57c2e143b8958af8bae8280c1a2615eb06998762c170a2764bf97c327414d95f2f860087f8c3c4a177b0fbd823ec1536159b05cd8326c2d0e095b0fa382e1c10820b2d0ed08200c199a0a6cba97c20043b0209330699826cc2ee664b0b497c5dcc15e60d330b59821ac10361feb1ab082c4c8f6e0d12bb17c210c1a6608eb0651518be196a15f4bd17c3004b85e0b5cb517c22ec2d7608790fdc8261411b1422f8af59d3143bd55c2f8b1a828d472c94c2fa3ae832a2e85f0d332a17c57ac1a25642f867882522885f3b3f0b2e5e0be2e26089331e78250c3b0a47cea817c2c4cd19e15eb0ff5822cc1a6616b304f9824cc15e67d18a3e7c300416ba0d1129e79cd3ce39e08cea9e7d573c199d63cfaea785db41a2245cf0ec29573c929e0cceaae7d0c84ea427ec0a2e7c300416ba1d8539a793b3ce39f77bd3d2e99594ed9e08790b1a828d462994ecfa4a78233aed9f0c0105ae9def4f4ba6565063c98b3c2bea0ab50b5a9ca02c59f0bfb2e9287a6c10321f5b30055333e2bf61ffb044d82e6c3e360c470edd99972d19f0a6b05f599702e19f72133f279d04ac19f08010b64824cc2de661eb0ec053d3ebfea54f5162585aec1376089b0f4d87c6c3eb67e0ab9a7d0c84ea4241412b5b9393afa9f1ee504945753e1a224d4eb6a7c56f418694d4fab27859b4dc9e1f6d0edb87614d0b20b3724a7c5594e29f16630ff69613ce4267e4f8f0d897d416256e4f8fb6856da9c9f0bb10b1892702ac9f7a4f0f2f924cc2b6d7a4fa687876dcd09e1d853d2e97a94d0b26565048d9a114ccba0b370b99822dc2e6e1f3704659382ab09f166310855a13e3b6e1d850b3187fb4d0b27413059b5fe3e100216c90fd8821c418e20cd70b6b91a943b0a0d113d2e99594d0b277bd063c821e4d08a665d0f4b8226419b21f970acb82e5c14ca16e50b228be642b89718fa5fb9e83ca9b6688ea0c7c311c80160d34af47c35744bea15aaa747c5c4c11260c1d0f21923041aba59853b28856ac3b560d330b99830ac10d6092b040682f74197a088caa47cd58412060a0305358c80495b5688f840085b24ba1e1fb104388335c961e470f347b825b49a1e0d1704819ec3a8e1f166d2d875ec3e14066a58ad87d7a4c3eda0d16a587c2e84e622530f8bb682524997625f50bb95743eaa1e6d0f84b69a11a9a1f1d85060c9422aaa1f16c90b898d58412da590f853594164e2b208b31e8b9b9eac21f2c4b3f055043e2bf61ffb044d82e6c3e364132bb07d0f8c2eda6b22b307c5b24659e1712bd07c5b242dd21ee904f4857a43bd21e15068a83444d7ee740f30405303e3ec60b44ba07c20042d921fb106388345c3b0a500f066b87db4a115500f9ab0821ac1a661f8b0fb69c04c77f216d73cc4831e41a8608993fdb87a5ad7ef096d205b52fde180668f6b9fbd076c441553f78b6485c4c2d4a1ea504d2856943b4a1d67067b85bdc16de17ef040f8307c3b920829247b965dcf5ee0c03337b9a134955a0cb70fb69691acdef0cef0f3699adaf5ef4af706779abde3ada7976a57bc7614955a0cb7058887db4c9ee17150b74877a477f275b7043c593de3e960d3304358d584d1ef096d335b523de179a17cd0fe693a3413de16ef0677834443b0a5ea532b29e974ecba172f26bb9a83418f208790b748306411320cd9065b984347c994d778652832dc2bd2610d2163515de11e20ae0bcbbc5c0ccd6d597786529a5de955a0cb6a4bbc7d2c19960d330459821ac17d650bcaf3bc5d5c9ced6e77860c991da9cef7a770f5b5d9de1a6616aaab3bc30743c86568106ae5e9de19ce169f203b8763a94ef74770b895c9de11d64c77328c589de3fda2b3ea13bc3004953669e505e0906d298ef710911055d1de13a60b7d3814591de3b0a1f39341c8329455e96877869985acc2ee615ab0ef99397280ef1e112e3d5fede3f32164505cb5bede17560aeb06ae82574964255b6a3dbc5c4c3cc6156337de5aede2e260d13058987b8ce33963b7868993adc16257db78400824243c920a210ae25d6de19b2396caadbc5c4c2ba60b930ba994bec2e2608930ba98208c114561b7840085b243f6208710b248345a9d6f172f2ff182ebaad6f7b5d162559ade2d921713205b833b415da16ed052e856ac3b560bab0bd5834cc2e6608b30659821ac15560beb0b75922dc190a0a2ea45bc7a8c2d464c991a3c82f72816f08010b649c71c2dd21ee904f4857a43bd21e15068a82c54b1ce7c970bda97f5c2e2216290f9387a9c2ace1f670bf38205c2c2e160105808329cd7ce0911316b83384cc6e42e705f585fac11660cb3057587c2c514166378ed392a443b0a5437068982c4c3ac60963063382f743eda09e333ac9eacc98b21666aa1bc57ac17d60d3304598206c15d61ea30b518efccc52617a732a387b9abfaf08010b649135c99726b1735f38b2dc2f621fb106388229c3e2e0a5706ab8575c2fae0c37054b8345cbb262edd0ec282e5cadae15eb05f5834cc1166) (ReplayFast.packedGroup 6 0xca418b6485c4c126616f30f95824a4103a165d0ae982f4c1a261deb05f587fac2e6608b30b598272c15560aeb0579b460419467d190b5eafa03088308010b64827243e3a165d67c0834cc3fe6086b058d961d417ba09630589940bc3fd69e810b5982bcc2c920c21057082504cb5dcf818b6485c4c2ee61e4b0fa5823ac2bd6171505898344c16ca0963065685b8c13a60bdd0b248328c18d616690ebc85ccc131659c161c0c5f3c1a5e421efec0c566c12b5bd818b648348c140609031ab09c0a410d60c6b0535859acfc720d330b99822cc19661ecb06558202c2e3609f30455afa05a302092905f2b8603a303081d0fb88e973c3031f1d0419a7a0418260d2d04d66fa0610020941061a67a06100208f10424906cc15c18e818f9282c94165db6818b898224c3fda166338679a33c11660c8b0ac58332c13560bab0fb582bac14f2165d6e408280c6ac2086b0635834cc2e6615eb04f5978c3b90308010b6485c4c1626502f0af5877ac1a6617330f958272c15560d2d044e95da4155a1d690b8a825043ea60c3505708328c2eba0a213abd64206100217136880acc0411261fed0b319a33c1626502f0459857ac3bd609ab05d5834cc2e66165d0f9582aac1a5a089d2bb482ab43d5a1e0904a0833c4dfd60a2105706cc06100216c90b899dabceade0d130af5877ac3fd60d330b9985acc126616f30ec58312c3e56081b055582bcc170a0b933e8c96a7c13ca0d2d05109cd4415c260cf049482504103a16ace880c5c4c2e460a031ab0821ac18d60a6b0b359f8e41a6617330459832cc2ee61f8b0655857ac3c36087304858262c14960c8b050d85e2c11568c0105c2bf004172676af04f29cabce6a277af3edb85f6414f2491efe00c7fb42cc6584f050a834b4fb6e45770f56630063ac60cf10489859243d8a7fe13b5769006ecee5768e200de37cf73e679f37cf95e7c12da53ff060191a742e060a030481877dc18be165f048f970fc17ba086b0635829ac1a661733045987d2c2b561e1b0b8d827cc1436755f375d54ffee07e1df7062f8597c123e1e1f2e1f9136c173e66b70ee682f34105a179f0ec299594ef7a7a5d0b899ebfc11d60aeb0699822cc10d6081b05f594c2af5ff171339bf8224c3fda16630589857ac3bd60beb3909834cc2e6608b30fa785aac10d6091b066582eac2cba4f7f05ee9bdfc19461f532bb485c52deff1dc30fe753dfe16ba173d313b82cf43cca0caf0f92999743f32649eb9bfd35fc194a1f250592826dc195e756f0437535fe10020b5d0b8994afce77e723f2b1f961fc2bd61deb05f5834cc2e6608b30445821ac2f66168b04b58332c17ba7e5f0b9e8590c12c60b3d0651857f42f8617d30bdc859e42e2a089904b2833e43b7a17410528561fe2e260b13068998d7c12c64a770f718774c10d60c6b0651834cc2e661f4b04858262c2e2a1d7936ed87f3ae77f17130bae97afc1a2616e305be833f417260ca3040d8306c2c360d330b9985acc3e9615ab04c587aac3be6541f0fe757afe2e2615eb05f5834cc116616f3040d82c6c19960b930b719a17c3f9d52bf8b8987d3cd0b250bf0bae912fc19460b7d04e19b64c1a2544bf85a193fa43ad616e30b99877ac1a2550bf84008300416ba723f209f857ac3bd60beb069985ccc116609330b798762c10d60b1b04258332c17ba173d04b182cf42bfa17b93e1f822643f320859065782104e8be1fc10bc2995243b01413f8b8982c4c1a26096304e99c2d41945563f840d8286c1a6608b30af5829ac947f43fb05895c8fe2e260b9338149239c10357c3f8be187f3ab87f220b0b79827cc3be60d33045985acc11d615eb05358586cc6bd703f840087f34edbe15810b0c87864123209010f8087b74e4ee1ea30b519a77c13d215e90ef483454441616f30699826cc17660a8b05e5857ac11c24e5904ba82b54822569df8b899477c3ea65d5ea8efdf57c9466608b29cf9cb0ce9c6557b04ae5db7e100217132b8f8795412aa0d0104409de0c91160bcb0fe5834cc1166081b05d582bac1aba095d0f5185d4cf9f578df8b89827742bba09a30ad18768c174617a304c98564c142e08370ecf87f7c15ba1693052f87f342e061d6d2eca9cfdc2c25635f8efb8787cfc3d7d5fb8cf9ae7ababf559925198250c5eb1755f8ee682f342f9a1723069185e7c173e1d853bde99594f4ba465f3f2fda164d08a665d0fe787d3c10de4e0b06575197e2d9217130f9282c94195e086f3a2f82e4c3cc61e65066985c542c3a7d4eba2fc7b8c13ca08330b8a87c742cca2320b42fc5c4c17263e0b0ef2820cc2e2a1f1d04b288c82df3f0a0f044f95c7c3f3d579f8bb794fdacf3f08010f4097a7af73f080105409067ad73f639f29cf90e642d45539fbb4f85c4ac73f16c90b8994b8ce9c60d5d04ae82874c8d253d3049482e4c2d4615e52ba09f5eae33f1f8d27f192a7c2d45419f8b4095c7c15cd5e9f8400826049d3f571f0fab5da7ef53e0bd304e9895cc12b97a9fb7a085c4ab53f09e50f718e6f2953f080f05e190af4a361629f8f6482d7413fa16fd2a4f9327e16ba15fd2f8f5527e19d215ccb24fc57f42f71449f84d9856cc3b660d330459832cc10d6081b05759fc7e2fd67e1eaf8fc27f43b416f1f85ae912cc2fba6572ab8fc7f34d5ed671f8bda9c63c3b9a0bcd0be6820b4ff1e421f110583174fa3f16f304f9877cc1a6608b30b59823ac2bd60a6b0b0d9f87ad23f775b23e75247e100217c32ce091b0c124217d0bf0fc5c4ca17a356105899a87c172616e304e982f74157a0ca2b50fc5c4c14c60d5305ee82df41945421fb9f78ac24d09a16470f4d820ecd7dd541f8b649607c2bca781fabb4910bab03f17150ebc82412903f086b0f7582f74cab60963255782baabfdf4977068985c542bd60965069982c6c611e0832adf7c250c929d6bef8ec28b12ceeb573efbc17876141a2247cf04b69bdbcfede0c2f2c77821e418f20cd9044c933bc14ca5aef05379851414720c393d1782fd4edde4eef8fb6876daeddf1d63067882d14bf76))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf118b6485c4c19da0aed05078227c153e1edf0eefa9c452e23095f7388c5f358e21a711f588b1c4612da8711852ebec462b560d3304358d584cd6deb118ee682f343ebe1d8525529def4f4ba7a7d31679fdbcc5421eaf0652859b4176e15e90b2e82eac11661d6334677d4461002579f41f085ba43dd209e90af4877a43c2a0d15110585bcc3de609f30ef9834cc2e6608b30b5982ecc12e60a8b0f15832ac2b5608eb04398262c3b96172b05358586d542217cd062e8217534221e5505aa83404155a16ad0eb187bc3342378eb50089f47b5423afe16c08b4844f1d6a01139e074846100216550f2a825541aaa0b550eee87a7c2b3e0d010440823742dba16b7068f832943b0a1e2d25529951ca116174f0b3696dacc215d811e808859543d3e159f0b8f85adc1a3e162d776074046f1d6a01104b69f47b402309f70b87878dc9cb21e770bfb832943b0a6546d7f0c200412da9be143f0b0f843c3209190f8085f458fc31e050abb61f8610021e5506aa8340498059be184009a124bbc21e430f118280ccc1e0a5d06869a1e412aa164ce1f0cd584ac6583e18400a3c85bdc299e10f0c82465b3c2f5e10b168203bebc3171334249cf843c8615ab069987a2c10360b9305e1a9383b3c31e2d0bfb66787a3c2f1e104b6b3985e94189e18f4d8796be3c3162d0b8f6c78794c27edae8f0efb843c5a0d1f04b6b07869fc68e61243aa0d837dc3096d4d7077b8724c21f8d65708200412da4fe34d708795416aa08dd0b6eb99842d460bc30b89963edf5420b92cd70dcf04a12657e32f4772b86100215810b0c87864123209f7068785c3c12020cdd0f6eb1d843c6e0ca504b6b038589c273e141b092a7c2b560d330f45a93868d861576e270f63841aba095d040e9983bb1c317130ad5876aca8a20d330b998206c3ad60b9305a182f0c163a4244e070c5c4c112683610bfbbbd841806a160f7b0d17043b5617330b459c30c3cee09853dae90c84e4a22b9ce3b0c5c4c2eda4fe37eb08224d06c238ef0ff68598c2b561dab069985ccc3e5609cb0555b0d86186a3672c1b0d0af4d091fd61a3c18e3bc2b561dab05d5834cc2e6608b30eb985bcc3fe60c4b0ae5830ac3e560b6b040d82c6c611e17b30b458212c12560aab0eb5856cc11e61fcb05f59488b42c31713298c835748e820bab0f51822cc1aa657d2d730d71ec3d6dce61bab9a3986140609037330b59866ac233732a4779986100216550f2a825541aaa0b550f4f8567c1a0208814350729862f5674e3065994e7c2dd616a2c930c200412da65196d509fb6c2fda15ab0ed582eac1a6617330459875cc2de61ff30f458312c2b960c2b0f95821ac16d6081b058d85ecc2d16084b049582aac3ad6091b0ad9823cc3f960beb66d0bee85618216550f2a825541aaa0b550f4f8567c1a020881046e85b750d42faa10b519d38ca73dfba18400856042c320d1904fb8343c2e1e7023291182035db4255990b319d04cacee0c030f3b85644130a56b740d07b6862e267d2305c973686100217135f5082035fd421e19048c827dc1a1e170f0f1b832943b0a0c1978d082e4c2aee17c323617c686ab3216633a09959dc18061e770ac8a068686420bb0ff50cd584eae5bea1840085b243caa0d5505aa83404b0220aad0b56832341a861d630b5497b6c18a186a1860196dabf5431fed0b3194523b543080172509e3ade9421619068c827dc2e1e17f70407a07043b0a7a7d05bb8758c19e20d450fc58212c1a6617330ed589dbbe94316c90b899c01cb21e3560f250c20042caa1e5504aa8355416aa1ddd0f4f8567c1a020881046e85b741a3e171f255287614b6d67a7d3fb7822bc194a1d63058985adc3bd60cf1326463c8610020c0105ae87734179a17cd0416ba4842caa1e5505aa87a7c2b3e0d1f0b8f92a943b0a62cf3d3e9def4f4ba7f6f045798a84172a0ca50b368f9c42d6e0b5b044d8296c196a15f50b1a828d43ac60cf1042082cf4135a0a310b1c8768529820aaaf490de3ad1d8281c104b6ac483e243083528f06c4876182f8c13e8f85c4dc04208934b108d58410d60d330af5a9084194a1f252e4087cdc3dc61d630489658862e26a8210af5877ac17d60d330b99822cc3e560b1b0555875ac15d6dc21040e859743fa615d305e9834b419465fef264c82d0bb84316c904948c23c17cae4210f71820cc2f86a421065285cdbc8435c815210d79dc843e0c770baf85b7c3b0a0c190fb69542b50430b1306898758c15c61ee32e40979dd8f81e0218b89baf041726081b050d834cc116615eb0535942f46ac20ae305899c8fcbcee1d6304f1972058f83421f063b876bc3ade0c190fb6919d3d7831fed0b3185975fb821d650b8aa8f041626a4010af568f062e46356132389613bfb8308010b64824a416d217150f32b67041a661ecb0655857ac162609031ab0859ac196608ab069699a63b38308010f95821ac1a5a35610589877ac2e661573055582ab43d5a08c10f786070613ee170f0f1b85fdc101eeec1a552832943b0a7f6ec760c200418020b5d0bb6b13042c320d1904fb85c3c2fee080f255287614fede62cf3d3e9def4f4ba0b9505bb8f9c416b6089b065a857d42c6a0a350eb1833c410820b3d06a2828c42c72084b3c51a53062e660a090fb9859238983449f5860a6303f1831f4b0665b8304159598c1c840ada057b02fd4141a0bc307f6829f40d860c56ac175617ab7060c34cc11660cb304358206c17d616eb3f0f67d062e268f4165208774ce85d8f418b6485c4c17260c1b0b0d85ccc2d661eab0ef99e07bf68316c90b8982f9416d21e6905c98206c14360d33045985dcc2b5668cf0b24b0d06195a165cc1a0d491df281fd4184008758cd25e0cf12a6c82c4c2c9215eb0ef5830841a66173305708762c10961e4125ce7e5062e268e817b2082e4ce47e081b060d8586c2eba0d330b9985acc3e9608eb0af58262c3d561df30689833f416fa0ca3225f9507d8701f6418b6485c4d0882ca410699857ac16260d1304b18574c2dc6165d05ee820745a9d) (ReplayFast.packedGroup 6 0xbad1769834747d0e5cdaf4f8c30042d921ec905aebf3c410821f1b064d8266c11360a9b0acd82d6c19b615fb05038561c3d0e17370bf8827d43bea0b2d055487d4410d27a2f7538824a43d621e7d0f7e828242bca16d12b1f82eb5b2e20d1d046685f0c2ed20b8d3b1787fcbf9e30b5d0518afdc413ea1df50fde8cdb43cfa15fd0b7e958fdb2e2f8f1044d82d6c19b68f70fc78de28c83e60a0905c482634116e1eb155b887b8c2eb60d13054d857ac15b60d33040483114bf5dbf718efd82fec15361e9b056d87d6d1ee317f10fa887ac36ee30bf30bf9a5dc61a66173304358206c19d61deb3f0f6edc616ba0825051285ff41671ab7184f287b95d7828f40f9b8c300416ba9971042085ad41462c571044d8296c188eb5710eca973acc59e4c9f04fa87ef41679b571866482f6c2b3617fb44b8877d38ae30b5b04ed8c6043b2a0cc8ecb8e66c42e2599718f8d9e97411361d9519be625c618020b5d04fa87ef42c6a0b3d0420857f414623992ff38c30043d921f810b38879c42ae21637058b8235c15ae1ed7060c8232413b60bdb044d8566c130e17fb7538669c62b0a4a9af538c2d74196a43e904369dd643f7a1efd19b6649c62f9a16850f819d5cb84e37fb319b6609c63dc60832fe38c276d78e3089b2d5a771c683d64a5ace38c25b54961ec71860087b243e729e310fc085ec42ce21e7104b887c9c112e165705ab8775c3fae0a370b1ba21c4ae3e08d6c438c5ed5a96209970542825b54962b0c17c609127cfa3ec0b174d882c5d1b620c031ab0821ac18d60d330b9982a2c131687b10be6b59830f63f4a10ee685c8c1a461d85060c87d243bb60bdb0f4d8566c3eb615bb0ed882ec464e608790ecb85b442b220899066c85c14142a16f8c6d8d02dc179a1ed7060c87d2413b60bdb044d8566c188e17fb15849d36b3363ebc105c97a6c72962e2d105e685f352102b6815ec0bc3042e2a1d9760d8c5b242e260a1504b2824a575620b93391f8206c18361dc3069985ccc11d615eb04c58328c1a260cfd2c0f6eac62d921f1d0be185974bfde16e3240f958fc1a6617730475857ac19460b133f0f875e4195a0c6b0b2485ccc2c12166904858262c3fb20d04ea58c2615096194b18f42820b4f245a4b1858a9f47c441584b184b6b02c541620ad70be699adc6ac2086b0535834cc116615ab04f98882ca91da0b18b06a1cc381630ca50f9282c94162e1797042b857a5c5a2692f0678820b42c927a6f3b5787b143ccaa3c1176e61cc79a62dd310bcbbacc4190a1d96f598d127cfa3e220b7a5082f34105a1ed7419882c5c183267d3254d60cc72102fd415e98eda057b01dd318fcc85d943e8a53e1063c734c618062b09205b8311c148e164705e6820b411360a9b0f4d87b5c16b60c7b0bbd87eec11a22b9d0b7482a5418326d41058b8765c17720c8504129127d21020856cf18f3944110a0c85054287a14162a1615048aaaf443b9a0bcd0be687f343e4617cf6a188353c3e9e17a70f3b87b3c2d9e09cf056787a5c2e9e08cf066792a94fede7a7d31679def4f4ba62a106528253c2cdaa7d1059b750c63f9e0b5d0f89a3f441a5e082f0617af744d23e08d13bde8ae749b361795044a87a5416b6175b0f3c8226c153608270693829ec3df21df9062c8330ca5660b3cc7e8c2d743e261d8305c185e0c51de1d5ed3e8c33c43ac6692f176e82c4c2c92422f0f629e9bb57a3092f41e8859543ece0d5704fb85dbc153eae610bb6b8b4307a386d104b6bd7437ba30b952b5b77746100216c90610820842c921769368c7d746179ee5d10507bec447741e5d18fd38565d4da2d9d10b878307dd3a1d9d1f768855ddd3a316c938e38280c120635610435829ace2b20d330459903ec2b5609f33814835743e3a3b3ef768c33dc2fde0d4f065b83294183265470b779936c816da6d18ae7855ddc5a186d1bdcf99e7cdf3edf51065287c94164aff517da8b034519a209b70efbb8b46cd6e35612340821ac14d671590699822cc2b5609f3050d9d0e319a308010b8995c7c2e0616190f0c834643c6e0b770fbb8a7143cc65a9f05c98206c1836161b069985ccc2d661f8b0525877cce045c0d18eb685db4136dff518f0f875b52ea1df5184b6a5d4532a217ef060fbd5450ea1f751ab8f8597b6ea30d0f2b8f8317b2ea30b6f0f0f91a75a2a27782c3a8f6d45f6a30cf72b8f833bbb6a3ab510f1b95c7c136dab518abb95c7c3e9e66b706018d5848d0275212190821ac14d60d330459856ac13e6548f2bf199b04a79d8d51b94e99adbeaa31f894ca885b242e2615a50ed2833dc16de1dc9041482a4cdced99518400bb9443caa09550f0f91a7418ead15185e587f2c10560d330459832cc16d6081b0bf59bedc1a25ee518fe7855dcae3dce518b89b10042f6a839104ee85774134615a30ed182e8c2f4609930ac98285c106e1d9f0fef82b742d268f914a288329412da51db2dea8300c3b0a0c196a2882b7ca52a0b5f3f6d82eac11660beb048975146df760912ca28c21dc2bd2176d38b28244c180615eb05f5926f41a6608b3049985bcc18960bab15bb87615bf22708b3f6d82b7c16be162d3fb777e462d920b250ab79b49496a20928c7c8c7734179a17cd056f82d7c954a1d853fb79e974c59e5ea53d3e83294c54215af043b859b412261deb0b9982aac196a15f50678928d3072308010b64afc450122ae914f48a86442d0216290b0b8580416028e910ee682f342f9a082d0af387b9c954a1d853fb79e9f495220c670af485db4d25e449f0570990bb432308012bcfbd44413020c37784899c7b3d2316a70b8bbd4435d231f6706abbd4431d2308010b64aa2443e220891064882a442c5216170b0082c05f922096d0ec299adc18063561063585ccc13161dcb0b95a0a448cde15e6c148dc0843f4dfc918653857a42eda4cbb58609127c140609031ab097e7414d60ae1045987614a61e0a1b3685833c4cc8215e73d3e8319b5123579f7a889c63de1230ca50f928345c172e15e90bb69a4bcc36d8091840b85f5dea21)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6075042082d6c3eb61fc105188226c3d360a8704c38776c3d920b2d0b44876d4f1461f49066cb25a416260d130eb182b8c195e0a6d0af896fa392d308010af585fac1a660cb3049987c2c6b79a169864a856156b521fcf0fa7821bc3d12ba69783487d243ae2c6690657857c4acb68aa91bda87ac38cd30a65064c8758cbf75ba698b6487b2416ba1591055887d44b9668aa90eda8226c13b61f490eb89d02c12520a690af2832a42e2a1fdb041d8559415361e9b0b2d8591c3b420cd90f1c9de6c167a0d330b9e821ac10360b1b184782f74b0ead970f834c300413b61ddb044d87a6c3e361f5b349982103ff530c4105a8b94a56f519fa9868587c2c1a660cb304358206cfe3db7a9860087b2416ba1f136f5487704126a0bc172d4832243d12086f55b885c5418cab5a905d897a9416b6175b059e8226c15361e7d0bed8209c3c76563f0654831a5b2e21e1d24206d6a62b0a1fcf6e3887d3bcb531f130fa48276c2bb61ddb15c08226c15361e9b0f3e85f6c104e1e3b0fad958fccd82d971064a826543da68aa93e49831a3bd53e0a9042a83254132a15850fe787d3db8e2086f0f44a8aa51552089b04ed87d243ae21df106578758c14ca422f058962aa63d9217db059d832a4153a1631057468aa62d920b5d0f8982aa413e209290fa48579413b615db0eed85c5411360a9b0f4d82994188e0827042d878ec3eb60caf0be0831a43d620b590f0e82cf4f96a1e5306119e36bc15316c90f6482ec416b6175b0fad8226c15361e9b0bed8216c3c761ddb5e94832243d120d490654821bc2f820aa955b882264125217150632831a417da165d0f8eb65c5d782723f040d857641a660d0b33626f4a63d921f4904f8877c419520caf0534858c446426ceb0b3299c93ca5394c90400694a7f252c529b69da14a6122ae9d0fc94c7734179a1fcd0416bc8a43b1e0a4f0f2785a5c171e0d370bc787e3c1832be290b1a832d54b11be29f9b8a38a55c52088548a46b8a7f1827d1f7b14638a63b2a9148fb14c3004a8e216c90f8d9e9741136158504ed8223c96662cdd33ac82aa42d1e0a8f334d824a3e45316850f81ac305f1827d1f3c75bf9c55cc20c010f898588d93921e5f05cf85d7c2b6e0c1951e482e04196aafc92fd99eecc3d2a172504528226c18de0aaf2d59acf2556e2095104f885d6cf0a25b73054d8233c3c6a0bc10f1d829ec138e47b50bfc6bf26192a1d950ac298ccc105e08cf6e38831bc59ba1e8904ed8576c11360a9b05bd96acc10b65f5b04a8827c584e1b3c985d8820bc1aa2dc71046768f26196af5c90eca85614105e08cf6e38831bc59ba0bdb29399cccbeb93607529f99facc2e4a08a5063794ecc155eab71044d9e14416b608cf2727876c393930b5d416487e54183208190bf48b12c136e0c770edb974942fb61fdb2f529e97411360a9b315082d6c140e0b0755649f7a4146a1635059e9c1d42dfa0a310f66826341361aac9860082d74156a16b519b6821045da60bbd1f8587d34136182c9dd248597c136e179f0400830059a920b81062082d454192550b4a64c5c94114a086f0657aadc43ac617150589857ac2fd60d330659824cc18961f0b0ec09b7c4148a5848d064c7b243e260c9504ca876542b0a1fcf0fa7b71c410de1e894cb8b15c41992089b0aed8776c2fb60cbb0b3d82dec150e0987041382a6c3d36bb710596878ec3eb61f853b05877c419520c6905f6878742cba1e53068e85f8c3f59cd498600a45243b2a15850fe787d3db8e2086f0f44a65c58ae20cc904208226c3bb61db505189bc7c3d361f510fad87ac322930c0105ae87c4c63027a5d2a8582d6c10821725044d876d41462168905438261c3f8e78a305969d6d42f5a17fd05198204b74939d09794485b7d9f120a350b1ab4124465ee24904da87ad4f45de2498b6482d743bea336d0afe87bf43cfa563f6cb887b4d509217250452829bc2d5e09e50b8a9e1442cca0ccf04948ae7414d20b5b044d96ed350930c011fa0821042d12bc7112607412616ba1d950ac29e324185e0ccf059eb71c414de1e89166e87f8df8e1cf898600ba62417020b5105aea96243d6a838905fa8cdb410fa0bbd2879876542b0a378106178333c2d5edc71064c82994b03617150ef2b65c307131ec90afd82fec11361e9b0f8d8356c2fb61f5b3f0587ac43b2a093106949adcb4b1309f533b985fec3b2a159b35b982f6cb265e9898600bfa2413ea15fb0bfd88cbc1136159b0eca87c6c17b6547106647fa2618020b5d0f5a826d410821f1b0b4d8226c3d360cdb04ed857ec140e26df06038f904141a0bbd0ec687d4496664af30464822941811f28985ae87c4c196aa8890fd18218c107a0a3d5c44858d4cee643e9323a89b7c3b2a17fb04e78226c1a5e159b6e3887c6c2fb60bdb21b2875bb711375b53b398226c2bf674dad444c30042d92ab090b1abcdc414121689064492ccc10827a2f176982aa43e361e7d04948226cac7e0b5b6cb887ac43e3a0be50b68a9c262ed21ff30405834cc2e6608eb0af5831acfc3dab09860090fa4a22615fb0bfd876541136159b3c6491fcc3e360bdb5ab8966d415919d098b6487b2418ee1db7065ab98242c6a0b5133b990fa4192a15850afd877ec17f61737059b8226c15361e9b6e3887c6c2fb6085b0f1d87d6c116e760b065482aa4125215e50b8a829943e6e0bf10be09736c16b21e1d3e5a9a5d3cc131ec974f8b1fc41462d009044d87c6c14b617db06838311c104edc0921f49444c17f60c950f4d87d6c3d62760b0fa8832a3b8131ec905ae87c4c146a0b3d0f3e958fdb2e21ed30f29bc0243d62175b0fad82a6c3d361e3b05fd877d4c53e0ca906728c193e0131f5104c695c93a0130b5d05ad857ed34e21eb104fa877d4166e173704c687ef5b8e2336d045b857f42dfa0b890f668768513c21706e3f8c300416ba08410f8d8326c2d36099b3d2e8226c15361e9b0acd832543b2a158505ad858ec2bf61587041d87a1c2e6e0b3704fa877d4165adc713d17ba9c4116e15fd0f7e87624839a) (ReplayFast.packedGroup 6 0xd3155dc85a5c162e16850f819afac3eda08d6d5dcfb3a42f6aa8b9485cb22e4da7678eb5860be304fa3e0a950aca82e543f2a0c19040c85fa458961dcd05e6834dc3d6e0c770edb856dcba4a17db0fed820ec18765ea53d2e8226c15361e9b0acd82d6c19b608bb063d855ec140e178704638596c2ef61e7b043d8300416baff19065a822dd597216d10518b3b642e6e1e790420858d48c5e92b9059b9ca6c82420959059e87e143fc67aa4c95cc5b2416ba92396b9c82cf412525f5b0af282825e2721714d65cc2d74136208d105a88bb4c166e17f105c4876843c720b3d0b9b828d509b2462f6a6c87cdb51731f036f9c722e721726d3b0ee682f35c1724eeec85cc5a15be71e0b9b69d9e3ad6182f8c13e8fa7ce5be731f6d069b67ce71a321f6d0f5b831dd0e7215b6fb9cc2a2d2ee2168aeb9cc5c4c12caa43904498250ce29d8739e4ec8282537b28b397f8c822dc17121d89176962ce7b07216d10b18828c42e6ea9d9060085b2416ba0cb50ed6a04e4155209290af285c55e2720b370ac2903cd34e2486926cd9e97416b61e7904208226c69ca163504ac857d42bfa5d50f89cc55954272563f391f87c754e11a1398f6c8770da47181398f6482d74195270750bed820ec18821635044d87a6c16b615fb050385e1c2c8e9a71231782cdd24720b3d0f3e8b90cac7e16d96cb8877942f86d23991399de6b247316c905ae87a742e7a0bbd0bc682fb4123a165d04a9a90e41252308f0af287c741a6670290f6c9de6b487316c904e4825942e2a1de547a0760e63d620b5b0bad87d6c11360a9b0f4d87c6c2fb60d0706238216c2c0e0bfb0563aa7643d927585060087b2416ba1623065a856b4171215cd0420858d48c5e88190b7e821a4ff661e82cdecc30043d921f13057287c54192a1695047485c549b367a5d18c082d6c2eb608db044d82a6c2b3617db0413878ec14f61efb065487d4553b208153dcd8794c166e1e1d0532831a482ea1f36d4ecffc64116dc9d98b6487b2591b208d105a887d44166eced9776c82b94192a1715303a82594985deed9f174bdb64116dced98b18828c45da5f6d9c5548226c16b60cdb045d855ec2bf608c718c0826542e6e17f12e5987f0509b21f376a6c918bc146a175905628318c162615eb0ef5b25a41a6617330f6c821ac12d62e4305ee8590de241d4d985ae8588c6a4298d935f482b1309b316c963348299415e2625ccc6cd7d6c993efd810fbd7236618021ec9065abfc64116ec35978ac8311c148e16470f238251cbd4a089b054d87a6c2b360b9b064a8265416b6163b055d85dec2b0e083b0513825ec3d0e1d9b0f5882cb42c620a3106548210576e2cd990fc282fc418d1c3598600857ec3bf60bfb31678226c15361e9b064a826542b0a1f1b05438261c104e8aa90f1d87d6c166e0b2d66cc831a43d621d710518b19a5db31f159860085b2416ba1f134d4c82aa41252cc590f8a832542d2a081526cd9e97463020b5b0bad8236c11360a9b0acd8296c150e09870413878ec14f609270f7d82cb59b321e5306349ee6c3ae20b37633487cdc17e208415174828c416261da10631878e4da69cc59860082d753f321f750b1a828d4167a1e7d2f97958fc19b21e396cb885cdc10821de50be187c6c2d367a5d044d87a6c2b0a0b5b041d82cdc3d62779b16348b92b3f330c0105ae857d54b32089b0f8d82dec150e0987041397d6c165a0b3d05deb36642f1a69e50b038241c132a1585054d8566c2e6e0b370bad834ec2bca1eb1063485c5414620a6576ccc210417e21f36e6ccc7c4c17da1e1d0b2e8794c1a3a17e305366966618020b5d05ad858ec2af60a0718c0a69c43d6209950b9b82cdc146215e50b8a829942aca1f37534c82cf43cfa5f5b391f85dec3e3a0a9b0b2e8326c3fb60bed042082fc4b9b5a6998f6482d7410fa0bbd0bde91c4c15899a998f6482d754132089b0fcd82d6c140e31810f58832542c620a3106549c1d43fb60c410b1a82a6c2bea0abb0bbd97d6c167a0b390b9e9fecc177a1e250eb885e3415c60bed0689857ac3bd60d330b9987cac13960aab0696830d42d59a0998f6485f6c78ea8aa8ff8cc5b242e26ab710b8aa74642bd61deb069985ccc12661d730ec58312c10d6081b058d8252c12d6d971044987b8cd6d208010b64824a4611e79c90419961d43b02092305ee9914412c608350ede6746616260d1304b18598d94318d198600876542f2a08950f4a87db43d6e0c770adb98b3cbd4a7a5d18c082d6c2eb61f5b044d82a6c3d3616db0bed859ec16f60d0705438261c104e085b056d878ec14f61607067da7fa410820a310b5abc86545d20b1306898758c12c616630f9b83494116eca198f718278ce051f2198f64af06411a21f51059b832a4131217376e38822db783316c90f6482d742b5a0b890ac4857342d9a08b70552832a556e20c450554824a520320c690ba2a20643d1a0a3521cd9191b10330b5d0afa85e342dfa35e4c80cc2fb42cba1f1d6cb885cdcac7e0ad904f1962bb3fd30c010f6482d7417020b510b1aac7a59bd20d250fe287cdde7d2462f0ec4856b4ff660ca9059e831a42dfa1e1d25f47cfa63ae21ec905ae87c4c8c5e1ff16334876242b5a0869059b909dc19860bbd3571737a62d920b5d045b85e25e5d20cb50ad6829a42c62462f0ae6824a556e216fd0b8a82cf412ca0bbd0bfc82cdb63d3c6e90eb8b07a4154a0bf14554707a63d921f13069287cdc165a1ff16334832d41a520869059b909dc198608c30f299f2d4fe5dc6e98be0bcba41a4a1f85231782d74ff66336d0afe87bf41249f2e9845b82a9412b20b377174f71c42e6da2e98600821043f820a310b5ab25a419b278a2f674c30056ea2571f04db82e7c171e091f0b2f830642d0a1f03369dac305f1827d1f5bb887734179a179f7fd4bcda43b2a08950f4a85d2416927a5d18c08210416b6175b05188226c15360d0705438261c104e1e3b367587c4c3ea20c6905f6878742cba0b2d0f29834743b6a0a6d061985733e6d30c0150b49e9746302)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b90ae285e6419c209650f04824a39a4b16c93845825742d4615e3044e95da412d2261f29cf614963da68e250b8f830b41a62b6250fd787b8c1a2615eb05f585fac1a6608b306598206c17561db30f85925a5d44a0ce10adc82b64179d8e2585e682f0cdfc5b6258fc6832d50c4a16b76512ba894c8d18625860c87db43d12ab090b1abcdc3d44b1f894f42b2896196ab2250be182f3b644bbf45069987fcc11161e8b058dbfa150a8ade85053482f942cf20a790fd7820cc12f20ae364e287e54192a09950ecaa209416b61f5b044d87a6c3e360c4705fda0b13104b0c010f6487c4d738acbc50b68828c59db21705066c8789416f6177b047d8226c15360b9b05038326c3fb61687061382e1c10820ca905968794c2c6a1e1d0536823342b19cbc58f6482d743d620b510fa88bb4c1952a0990fed820ec11360a9b0f4d8336c1176157b0afd8231c2cb6177b0f3d8591c2fe21da10512878e5858a1f84dce2c282417121769176985b443d61c9c5af529e974c59e82c518c09c164152a159505ca820642fb61fdb041d8226c15361e9b066d822ec2af608c70bbd879edb58a0a0905c485da45da616d104d876b1616baf5450512833643f0a17050b68826c416a22ed30bf8878e5858bd4d93ecd60b1618021ec905ae87c4c16b6175b044d82a6c14b617db0413878ec3af616071625832a43ca61f5106728787418d21d716334822bc1a4a0bf10420828c417121da10f1c82cf4146aa6990afa6fd162e261773068587d2c2b56156b0475857ac2cba0ca3068982c4c17da0cad042182d0c15c61dd30f718318c3ac6fb790b8a87ebc115e0a09063282de41a4a1eb9066cb9515ea8a0b5b0bad8226c15360b7b3a9a9191bea8b3181382c82a54856a1fdaf2a2c2154192a42b52323615162d921ec90fd98782c3d160b1b6f4287ebdfd0a0a6905f2820cc15c6aa450fca83254179e59c1048285b442cd20cd9532287ac43ea22ed3065482e243fb6a3850ed0699163d921f1305ad8226c3e3617db0413a61158709aa458f6487c4cf4bae84505f6859743b560bab0bd587eac2e6608b3065985acc3ad6170b0b7585b2c1946171505a182de43d7208392ce0b4e1416b6089b0bed8209d308b7c9306547a116180216c90f6482f3cb38209050b68859a419b2d38505ad85d6c11b6c385044d82a6c2b361f15044a82a542d2a17db0bdd8209c3c760a7b0f7d832a43ea27b9b063485d3c3ae2c669045782fc410820b893c5174e16e0b2c6850feda8e161536165ae1c2c30043d921f1305ad85d6c11360a9b0bed82dec104e1e3b1625832a43ca61f510672831a43ae2fb790fb9823cc2e6608b3055582bac135a0ca306318758c10864647045785e5417e25174ff42d41ac89723400ef42c279504e19e858b89826743e3a15d30689857ac3bd60d330b998d00415566e7ce342c5b443fa217d104d885794120a2ed3066c82e243b418a85840085c4df10a16190f0c8246414ee16850f8199b141a161f0b0699832cc3d16081b0bf5825b41a260b130b3182e4c13a61dd30482855dbf10b08010b64b5be419021f110448832443e4e1f67040b8585c2c020b010fe48769cf73e16850f8185ed4d1ee1dcd05e685f34105a15e70f73ac4142dd215e90f0a8345418ba085d06539127dee720ce16682ae4143eda0cb55584858d5e6e291490f44856142cce1fa70bd387b8c15b21f79064c9cabb9a0b16630589857ac3bd60d330b9987cac13960aab048d989dd86c1b9058b899c8fc1726081b06998342c2bd6d4f90adc6c41612dab0c17b9cb11e50209a1058ee187b641a0981058b89b27e52c0a08eb0575834cc1166086b040d82facd19e430b0689658162e26c2050435831ac14d60d330b99822cc2bd60b73050d8344c16269d190b3185c241726fb790ae9b0d03840b17135ffca2015080ab40505c993fa410360ca30699929dca85db4058ff68598c2cba68cf044e822cc135584058bae8258ce47e68cf0ff6822cc2cba09ab044e620162e26089360028258cd19e08b30ac5b5fe3800b0bdd225f8270c1945bff9f4fc82f7557f297f90b718344c2bd60d330f45b5fe6b3821fa6cbfcc5c4cb7de0b93060d8286c2e6608b30f559a33c113ac340d5fcc5c4c2c9209496334a97e4fc3e15eb0ef5834cc2e661d730ec587cac13960aab0b8482e141a5abe810aec96a7c135a16ad05a982e4b4bf3081b060d834cc2e6615eb05b9a74642e11e9f98b4c8590c19f1c9f98653830643eda0cb55584858d5e6e28e2948a485a2419121e890ac28bb4c2cce1fa70bd3bc1a483d66759063375be6100216c95dbc85ec43f62087106388355c2fae0c37054b97a7c2d0a1f0304b6b11e5f6f20d17487c85ba41a2a1f6d4a7c7f3e615d608b30b8582fac3b7215b905898344c137a0cfd21e4753e619fa0d12ca7cd9adc5dba5d930ee682f342f9a0b970b6b8335cceb20cb504edaac24113616357804bc1a321f36d3b0ee682f342f9a16d7066b830643eda0cb55584858d5e6e28e29259983224a8161f510f4bbc1a58cd2675905cb7ede62bd21648ddbce71c5ef72176d4a58af5e4ae3e0b8f0f8185a15a6f39fb93e8fb11e546f308b30575a0de61436e0792c2e6f5e6100216c90bdab3ee4da76b0c17c609127cfa3e0bcd0be6b11e5df72ce7904e4a05e521021f7104a485924184217090eb982dcc1a6617330475857ac18d60c1b3f0f605e73f7208b304d582bac1436d079703c8e33b9cf316c90494b19e53f7208b305758286dc0f27b50e33ce42050662b681786085c5594f2081b0699b31e394f308010b89a21e417267d190f8e8597568f21d8104a0b31e41a66086b058d961d4cb5e4a3ee63cc792c16cac1b106476d1e62c12ddd10b248302c195a4aaee23cc5dcc11e60af30699822cc2d66086b040d82badbf7188798499834cc11d6e078e83cc5b24139241b8f03cc24cc15660d330b59857ac3cd67e1eefdcc7facfc3d9fb98f999c5b3df731f0357dcf44057a61cfb9864285a14191df7b984b6b9ee42f9ad661335b79ee74a52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d58bdba035305ab5b83059199adb79ab085f4e6a77356110666b6ce6ac200501aac5290f2a82d541a020881046e85b742b1e1685606a8787c3e06cea550b082e8591aa09110b5b723562e265b8324de8344c13a60b93040d9a1dc2c35c0d5fbaa85c4b01ab1f3965aaba8555eaa9f55b35bb5985e941af55c7aa9ba2cedbd8f5586888787beeab6e8b3bc182f2c3f960d3304598206c17560aeb04ae835743d4616a305e99f80396ab0c85048aba855d3a20d117fa864d5610021581050c858643c32091904d385c5c15ee1f010f6e9e3ed1aabb95552aa829dd732a0ba10f81965d34aabb9953f9a82c443ada1df6dcaae855414eeb99505d0927641a227a9d2dc1877dcd2baa16128ef785561a22b994d0aac5b243e721685592a87f343beeb99505d0824443c6e4e7d068585c2c3e160d330459832cc2de61e8b0b558332c17560cf30f24b41e412521e690b34b1f8364ab1f034e2a7495612ce0c5705b78207c3d1e168547ca9c04378ab156d352e9ad4338ab5b350f5c7b1562e2684550435831ac14d60d330b99822cc1516098b050da965308ab17131c79a8154142a1de5482a8250c2c860b9338148306c4b9aa104c82ac2be44eb29d94d02ae84e417bae9f9054585a2c1a661733040d8232c19d68394c7cac7d2c19960d330459821ac71e69fb8d3cac2fd43bea0a3524377ee562ada6a5d4fdc822cc13e6174b04d58286d48caed957ccab4053272b5e7d049478e562adaa3958f3594bacfc7183958b8985c5542721565232d67656c2b60ca2f6cac5b242e26a4650b2e87f4c16d217e4eacaf40542cba33731c7969656b3825e0b05c9616561a866848fccac2794aed1b9958f6487c4dd42a08ed04f6857b43bda17e70aeb82f5c2c1e1def064f85a7c13be0bdf0bef8214df52a0c850b176ba56ae3e085ee74ac30042d7609bb044d87a6c3e361f5b0ed882ec414624324fd4aee25418061f031ab08280c120617030627821ac14d6085f0699822cc136615ab04f98882dd92a166d0fb6b9253d92b096d724a83295692a4adb7a506d256179a08df0ec29c493c92b17b74a589d83c179a17cd57dc6e257c22a0c4f558a825b5496244db224f932ec2abe1dcd05e687f34105a08df042f876158e2a83314840a3a043cde0cb538928ac24148e720b054d82e242b0e17ace38ac5edc194a0c191764876c414620cb525f96ac562cdaa4b1226dac304893e7d1f623cbe30499760bcd0fe6820b410be9615588a820042d9217134198a42056d02f0c10b8aa445481ea0b6504a4bede41392cda50610a97e42e120b930eb98574ce85db1158f25a5dc412959115e0d8858bbc22b1f3904b6a92c489b6b0c13e8fb11e5f1826beb369d8217c179a08df730aa98552c2b1f6d0bdb798578c2aa615d1bca7ee38c2b17b7060cbfc64196a1e6f0b92927cbd42b16c90b89bb1c5c1ca0ced057685bb43b260be704eb8775c141e089f054f87b7c2bbe1ddf05e4830a4109e6f9f0b4287c0c2f6aa0150ee685f3412be096d680a82edd5fca1e150b2e856ac1a66086b7b72b9793a02b15e94fdc8b9cc2cb9a015c00aaff94176d80158af485db4da75bfe58fc4abf943c2a096d369d6bf961a62cde50b92822942cde1eaf04b6a1f9412be17cd438861f962c1a1d630589857ac3bd617eb069985ccc1966086b04258272c15561db30f85bdb943d5a0aad24da834542de26d4f563287ae39bcb86e50fb6a5c443c5a096d42f2b97962cde66b705e6ac3930bcbf6e5068ab9b942bd61deb0bf5834cc2e660cb3049985bcc11161d8b062585a2c10960aab0f85b4394170a1d6339f587ab444021d71205a7db962cba0bab045982fadcdcb0d1305898278c87f586e58435831ac14d6166b0f35834cc2e6608b3065985acc1a160a8b0fc5832ac2b560a4b04f98322c2f160ab366728345412da165ce672f6394170a73eb110085615ce22095f0fb6952643ae2096d0eb187ab3b1cb97110f16b43942cdeb0e505e6825b414b9b0e5f23287d7ba1cb77eb056c828bbc1cb16c90b89ae1943d4a09a50ad28259c18ae1657067b82dbc2ede17ef040f8307c3b921e8f7da885a143e0617b53ab6832dda6ca8b650b7785f34d1ed8b65f632878b526ca09eee9b2c20b4a5599365860cb25942e4a08a505d785cbd2acad5650af585fac1a660cb304998312c3e16ee64eab2c25b4c76d95658400821ac18d61e6b069985ccc2d660d0b0fc58292c156663f0e4b2c25b4cd6eae650435831ac3cd60d330b9985acc1a160a4b0559b9194175eee659d719dfab5ccb7c270af5877ac17d617eb069985ccc11660cb304998312c10960ccb0f859c04410ba826506228bb743ac64cc90b788353cdbe21585364e82ebb04cb1f6d1039879f417ba09636ce07b196179a68f6d632c200411720a210aec8338417ba1641260779196196a8624d232c5b24a5b61712c232d331417b9f865b5759ca4b70cb171346d2827742bba09a30ad18768c2f460a17041b828dc3b3e1fdf0b498593c2d0a1f030f09857ac17d61feb0699822cc2d6609330b798312c2d560bab05798882c85d65bd50ee682f342f9a0adf05afbb69412da585d043b830643eda0cb54312aac242ade1635226482825e6e1eda59390822759b4b096d225c6369610028a850b2a8795416aa1ddd0bb38255c16ae1e9f0acf83404110208dd0b6e8563c2d0a1f0367528787c3f9a1d6d3bc182f2c3f960d33045985bcc10360bab1105925a39d4b17b504b6b4a941a3e17cd2accbca9563c217130f74827a4441671411a0094b8c1a667a9f0af59aa93e54bc1e126f08882ba54b17130b06a22943dd209e90af48882c680216b70ef9834cc3c5a16b30475857ac2c360d130589ae2942e3e0bcd26f08354c3d45b8a58b898598c17261ee3065aa18943f5d88a5f0528598c3fda0b13202982ab3c14b1713429282e4c10360c1b050d8586c1a661733045985acc13660a0b068587d2c2b5608eb0af58292c3d5609eb05c5877cc1a260b130eb182e159a4a082d0af182f3c2d9216e5056c85c54cd8a) (ReplayFast.packedGroup 6 0xee8d8b8a8597415ca7d94c746c56ac17560d330459824cc10d6170b5b8671a362d920929336c85bcc13e60d3304598342c3e660a6b5b867ca363bee1fcd7f7a74a363dd209e90af4bf234176e828dd646afad3f91bcc8d05b78207c196efb515646c24457329cc8dcc4685c4c2b461da3050b820dc4e4216f30699857ad732a1e130f819ef63311b16c95cca82e853e1a09110f089ee7ccf3e09290b79834cc1a164e7d7d9a87f3418ba5c3ecf86f79d43c6e0ca7068b85addee1b0c5d52586dc36174215b90edcab4343f9da70d8b2a87d9c1aae09f70bb782a7c3b3eb30d0af482c543d6ecbd578fa6cc3773eaf1f56deaae65417420d110ec7bf4363e06850cde86c5614c751dd0d854e858c43b124334d686c20042db21ed942327d436f93616997dca82f742e2a1f7d6286c2de41945850d840085db53f72c4797e7ca7ea4116609490f24856e43b720a1b0fa082c85c0f21d80e086c300416ba0a19058c85c643e321ea70ad387c5c192e16f70afb8243c187a163d53fa859ddc81af9f50bda87c0d681ab7f5049b830643eda9271384982f34181e096d3e8fac305f18216237f8c823dc59ba0bdb0acd85fec2d8e1e8328a26d036174269eb4806824dbc81b1d9505ca87a550bea082d0ee682f342f9a0c0f0ffbaffd4174269eb049bb40363e06900d8bb6bf3e4fa3ec4794fdc822cd06f1bff5ebfa825dc3e06b7f5049b85c9411eedc710ebb6dfd62edad378ebfac7b24e5360d292d4d69fd63e72f9f50bdaa4fd4194a1f255f9a824dc2eeec5d54a589127c179a17cd419864fd63d927f610ec285ee42d7609bb044d87a6c2fb61f5b1625a17d43b9a0bcd0be6876c4181e1ff70b189802c195185f584b6b1753f3eb571f05fb6e7d6190a16850ebb8219d93e9a9f5ab8f85b9b93ebb99505d0a01d3e3eb091f0fe6b20d3a3eb571f0577647d6f936e1f58ab6a8e5471e5c1f58600830644a91fef58b53833dd26a9def58f6487ce59dea1f295cca73bd63d921f135cca85a94174a17a50fd28559c14ae0af70fb782fbc2e521f930629a3dd4179a17cd0fe6820b42bde1eef057787615f9ea82f586428773bf9eb16230f4eb9ad509eaadd505fdb0f543d36f8c10b7d85c9c2eda1e33055b8306414a984f58b1187a75cd6a0a8315848311c11360cdb0abd82bec2f8e0b270f198295418320ab70bb69127c19c683314fbac7cbc118a0cc5052c85fc31eeb096d7bbae14a53ea9b7758400a6dd42d0217110573bedd42d0abb74fdbaf6dd576ebe1550ed376dd63e726d3acdbac5b25caea1f390b42b20d59aeac5290be4986dc2ee608f30699822cc2d56086b040d82eac15d638f33175735d7cd6a08e704ab82d5c193e159f4e6a795d772ea08e704ab8327d01aa158edcbaf25d50a5208a7054bb85543eadc975f8ba8229d3ea9f175840085b25fceacdd50fd8821c41a2ec4797dbc7f9d6152ec528df3ac5ed5ace9de758af482c54194e1eb70f1b832dc176e09377d9a759d7a8ea1e6d453aaa9d588ea0d370ac7829dc152e1da70f47a354354eb0a190afb95c7b14eb1685413a828643d4e1f170b7b857ddf0ca0936c13aef1d416dec0d4de3ac2005b9aa16190f0c824642d4e09a70b8b833ddde69d47585078227ce072ff3505db711d63cdab87505b7bed4370eb0801543a82a042d02571ed43af9ad526aa571f0b2a8239c12ae0b57064f8567d96aacf34c03af5ad42f6a1fcd43dab4ed414321ea70f8b85bdc2bee1e0f0f87859dd0a521e1105b6824db0f6b16a50ab38295c15ee1f6f05f78287c131e85290f0882db4156dd3b5ef5a878451b6a83b505efae6d3076bb9b5047685f9c2bae160f0ef78327df36a17b6c6dac5c44114e09a70eb38239c3fce1e17055382db50a51f9b585b6b4b53736b17136068afad5c36a15a30ed18564c142e0837043b926f41225e1b5bdcf99e7d2ea2fb5149aaa03537d6b15df37cf77ad62b1e0a77054b8769c109e164f0f47879b58a51d6b58647834443f9de6b585ae87c4c3c7a093d069e8760c170617830fc18294c2ca60817060b85f5c3fae0d0f0bf787a7c3dbe1fdf0fee85e4d096a1dcd05e685f343f9a20c7066f8757c18be08850b428d12c1a220a4ec25aec2d42d0a0b1542948293d732a1e11068887edc16da0c5ed85afecd4ae3e0c5f5ccaa7d542eda09110fdb7fcd616da66b6df9ac32942eda0936cf9ac22ccf425ef358f8087b751aa9cf35cb9aadcd5f66a9cd4db9ac7f35c2aa1e1ecb9ae9cd42ada16b6d39aee6543ada0b110f0f7ecd6100216e90f74827a42bd2c33504738255c3ede0d01044085add732a0ba11ed070cd73c6aa535052b8882c2de609f30ef9834cc116616b30475829ac2c3638f321498773b4a6b8135110585bcc13e61df30699822cc2d660d0b0475829ac2c3638f30f5190a4cdc260ba10433ae653026b08a7068bae65412225e9ecf1af18d42f6208a7052b8575c2fae0c37054b8345c194a671f274f718d6441616f304f9877cc1a6608b30b59823ac14d6161b621a82d9c3cae1fef0b0f8263c156e0ca50ec287845496273c11ab0b0f842cda1d6d0af78d02c3dde0aef05a78bb2534e1c435ab8fba0d4d2b2b9951ab090a4c10cde83585539d2e57329c8358b2a8339c1aae1757047785a7d2faa15e9110585bcc13e61df30699822cc2d6608eb05358586cbcee38f3214985f3b2fab9f5545eaa6f5416da67dd0f5b82e84b8f5dbd5e5ea87adb37ab156d0f5b8247d97ab0911573062f563b1ea3d50fc4879b4123e0b11573068f562ada1eb6e1ead8514821e4ccf0ee785ebc169eedd5a70587cbb5bab0c2d53ca73757732ad5d5046b8247dc5a9d5d58588a9755c5a2c2d4d2eaf8b44154dc5d5860082d74163217190ad38325c3dee090f756a9b4ecae3e0bf70ec2b8b44126e0ca5060c85ee42d7609bb0add8226c3d36159b0bed87d6c17b696d50fb688d032dab1e2d0b1687fdce4320c0f39f093a3d0b2a79e30ebb7ab561742b2d50b3bbe194f2ba6f58d96ad5c7cfec1d2d5e294a0b5585a9e2d5862f8597d79a9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b50aba96fcbc03be6b565f682e9c3b0a0ca523e982d6c2eb61f5b1a408226c15361e9b06838311c2c0e09bb043ca41b416bae6b50ee682f342f9a1de75ef68279b97db1f037ef6878b43d621f5b0f4d82fecd9760bcd3a6d8779bfbdb44db04f36f7b75bda0b3d055a82ff43d99aded85ae828d418fa1d8cfaf6e57b42eae169f5386657b62e26aced04ee857742b460ba304c98564c142e0837051b82f7db9da0d316b76857a4441608770b79827cc1a6608b30f99ae6541742daed3dec8244414be1fcd0f3691873addbcaed056fa1eb416be17cd2deaae655e5dadaed843b9ef6412220883052f72bb6179ae2ed2dea7cbb725da1f3938689aa7325dbbc550b2778bb7f9da0a5f70aa87c0c2c9dfced8bda8220cf1bddced864285a14162ac9f4d676ff9b58f5a9d6d0ee682f342f9a1fcd0416aadb5c1da836d7476aa3b42baef0ed0bdb7a3b62cae8b6cd476ec3b42f620b177876c57a5fed9b0ede9b6bfdb42bd2e36cf076c7c9c2fce15e75dd687b9bfedbb99505d0bddb417ae0c9f0bdbaedb5fa1a0c4efbb6f9db416ae0d1f6dd685c7bcedb876d7e8682c5dc6d9876dedb698a0576db0d1161b676db63f1e178f0b4baeeb356db08970b07bd1b316db1def04f7aeeb42dddd36d866ba1eb42dade36d8edbaeeb42b6dc36d842fa5eb306db08ed0eeb87d7d775a095eceb6f79d5d31a896d7cb682f9c13ae089f0fcf8ee84176ee15505d5a7cd4109df96d8b6485c4d92da1ea504d282dbcd2edc96d84b6addd312db08010ac0858643c3209190b5385c5c19ee0a0f779a7f9b63f12ba6d0bd887c9c112e165705ab8775d8f5ae66d0fe6ab23411ade66dfd9aae655eeea09110eb68235b74dbb99505d0a29b4190a1685058aa01d314db08015236856042c321e19048c85a9c2e2e0cf705078583c3e021edd7a36a35543dd209e94c467d1b6179a17cd04168203d0f5a17f6d236f81b42ece0b6f044f8327de0da0bcd0be6820b42e3e87ad068f7c1b7f66acd750eb69ab2320db096d4faa781b61a62828d048887845f6a27b9f33cf95c7d5d2a0b8f0f81a9eb43b9a0bcd0be6a5eb62f3edbad05cf69eb7f66a5572e3d6c2c5573e987ad8fc6828b5775b160d6dd6f4a35732a0ba179c6b55342f6a0d11048883044d1621de10f8d8326c2d36099b0ecd8226c15361e9b0acd82e6c16b6163b045d831ec2af615fb050387b6c2e760abb0ac3820ec3f760a2704bd87a1c128e2c4b4156b06b4176e0ca70b5bb72b3835b16c90b8985db5ad5a0ced057682f9c13ae0a0f044f8577dab2a084eeb56c20050d5a9cad05408285df55986ad8bb3accb3f55b08010b64b9ad5395a1f110448832443b4eb98d0f81bf3e53f521db9044cbbcb5b31982ad867b832dc2edad254ee56c25b5395b08010b89a22b42bba15a30ed1820dc2c9e0877048987c0c2bd617eb0ff5834cc196616b3049987c2c15e66054c456f9ad5ae5aa72d0f1b9d2e43e06fcf94fd4876e42b720899479685615de5b08d176c685d94cc318f2d859b82a650b1a1736eb96c20043d02c4792e5d69cb7d65a0a77623c9f47cfa32db2d8f998c82d10f1eb2d8400b40342c321e19048ca8553665b0801735a8795412aa0b550eee8255c16de099f0680822042dba158f0b5b87c0c2eda9cd52a6c82cb4115e173f6096834943f5e0bcf0b6485b9415b215b9068582c2c1a6617330b799bfac15561e0949ca704b63d921713735abc8b42b0a08d131d485d943cf216d10b18a3f34f0321ef90654834cc3da60899055487bac10360b930edc9a66ca6f663e90f857c8b63d92174f5ae685bd411ea0b750f9f824fc1a7e0bff05e7857fc3dfe0aff047f85dfc16fe157f0b3fb8f342d8add0d06548bb4c15521f6547e6834cc3dd6a02d047982bcc116616b305d587faca6f687ccd016c7c4dcd6a09490f24875c4141235730f0e8794c2fc67f2ec7e6c5dcc1a1615eb04a4876e4d4261d71044c895eb0f9b1713040d8c23c1726165d0be182fb418d2178d0eb88210c12926a33065178f363f5e0845049c82b642c7e15b905df8342c3f7e0d33063f8762c170a1e3edae6f67343f5e48d905e782b8c2dca0ad906898a264c95dd9cd8f64b9ad42d8a0bcf67668332c2d9608b30b59823cc3f56dd0d065a825243c920ca91769875c41412cd991ab973b363d92f2cd0ad582eaca0d60d330459829a42de608f305f5832a52e9a0949350987d946a421d7112bd7cb362d921ec905aeb9ad5019a974d067a85dd5ba1a0ca9176982aa43ecaa699049482cf42bca1efd043682eb414120d1d0f24859742ee608f3067982fb41a6608b3065985e343fe60aeb0f858210c2ed215b905028328b019b16c90b7987bcc1a6617330bb9857ac16e609490f249a84d149a1708cba6c5b243d92e6b56e86832d419521ef505549e8bc12521fe30af2821b4175a17150504834743c9217730479833cc1a6608b3065987fcc15d61f0b0bb4876e42b720a056286755377d6ab94d05b78267c3c3e1fcd0eb6b0353729b16c90f64b09343e7252d90f089e37c3e360c9b0b4db0344cf3e7b9f7946bed45d31a80d5044d82a6c3d367d1f623cac305f182428105ad85cec107609490f248b12c1412f24d065482aa4125254b92817a293612d2c340f926c5b2414d216310494b26349172ee8ce126e7134142e0a5f0b278220c85d59c4db3cf9ee7de51afb515a2695c7c171db44d8f819e574b2ea850d04db83064beb2e18d474687c6c1936169b044d82a6c3d360c7b0b9d820ec3f76096d3e8fbf3e53f521db90adc8226410021ec9735abfc6410dedd0d065482aa58d1a1e790fe7aa6343db216d90b8a958fc18cae079235a8760415321f4ef9c6c268c2c2e0c370b878307c2b3e1ddf7ba88344412221e4f7e86831dbdb1be6b506089a2c43bc21f1b044d82d6cbb35958df1ca9b86c3b72f50d0adc616362db21ed917216e6362b0ad98d8bd3bb1543f4de98d8fe6af9d3531b15e50fe7726363d920aa904b2832a43e9e16315e86786363e960ccb0699822cc1266086b0b858e3cd6e19) (ReplayFast.packedGroup 5 0x166d7bba76777d63a16a50ab38295c15ee1f6f05f78287c3e067092c8eefac7416ce1e570f7b823bc3b9a0bcd0be6857bc3ddea25d04c7aa37417420911345882adc3e36089b063d855b5d63a16a50ab38295c15ee1f6f05f78287dc3eaeb1d0ab38295c15ee1f6f4fdc822cc19960aeb0f6487c4dd63a16a505d2821942ace0a57057b87dbc17de0a1f4ac69b86c169e1db90ac28234411321ef8d46ee2d741806c15d758e82adc1832096d0fb6b9ad5d63a16a50ab382d9c14ae1e57057b87bdc3ede08ef05f78287c2c3ef8c158609f47dfe320cb50bd78b3743d1209db044d87c6c188eb570c5aefac7542ba1f950ac282d3c3b9ea95d055b87db5cd6aeb1d05b38795c15ee1ef70fb7823bc143e161f53ca857ec2ff6089b0acd87c6c17b65959166e87cbc83d617aed4aefac742d4a1567052b82bdc3ede0bef050fa47d342bbda5d60aec55b5d63a16a50ab38295c15ee1f6f05f78287dc72a38f3758e85a942ace0a57057b87dbc17de0a1f6d96a0873b4bbeb1d05b38795c3dee08ef055b830657e3a089b0f8d87db583e9a25df35abac7416ce1e57057b87bdc3ede08ef050f8587c3e721d850688b7bd42cdaff9d0601a2174156e0c192d508d584169e1dcf04358f3cdf139885df58e85a942ace0a57057b87dbc17de0a1f224fabee3ff3be6b5758e85a9415ee1ef70fb7823bc17de0a1f0b0fa02743f12f59d158482a0c188e089b224f8336c2af617c70f6487c4dd63a16a505d287e942ace0a570f2b82bdc3ede0bef050f8587c2e521f934840bf50419c69f74facec30043d921f13735abac742d4a0ba504328559c16ce0a570f2b82bdc3dee1f6f047782fbc143e161f634e82d3c864208d13e61912843df209b1042c87e6414623d65042087c6c11366a2f051c85ebc893e9080e34efac742d4a0af70fb782fbc143e7d1f7c609127d61821dcf0b64bac742d4a1567052b82bdc3ede0bef050fb32742e2a15e56b9c824a3993beb1d0b528559c14ae0af70fb782fbc143e15654840b06c3f13be6b5758e82d9c3cae1ef704778587d9d2abf1d044d87c6c188e6845332ebb7542f5d809df58e87db4156dbf1d8f6487c4c2c461e9d758e82e942f4a1f9306299bbcbae3beb1d0b528559c14ae0af70f7b87dbc11de0bef050fb7873d63bc31d050c87a9c3e2e16f70afb8783c3e1ec7ad4e38b0433863b0c010f64bd7b42f0217110b4887a44132208a904538269c3ace08e70ff38785c122e0b2963d6834c5023a0ba1588e824441a220aa705d3857a5fa19b11d8b7387f35f66a795d6b3a87844174d811def0eaa7d42f6aae1cef0ec5ba42bd2f70d619a6b877f83a1f890bb6addd4893edb2d0ee682f342f9afa1d0f81a0873f43b0ba70ec2826c416b61f5b044d87a6c188e09bb735aa0cc521020a670f33a3a04d2b5821d9c67a1433f83b1f130f4e82a9c1832e01d06019b2ec3b9a0bcd0be687ac43bce09e705ad85d6c11360a9b06838311c2c0e1f87580e856343b1a0ad3048e6c07616ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x176d224fbddd529620bcd4840780f63e06c15d758e82adc2e4a17af758e85a942ace0a57057b87dbc17de0a1f4938aef74179a096d7c60ac304fa3eff18ddeefac742d4a0a57057b87dbc17de0a1f36877cf77d63a0af70fb78287dae3ad1f50bda834c5d63a16a50ab382d9c14ae0af70f7b87dbc11de0bef050f8587d23bad9dd04c783445bdea) (ReplayFast.packedGroup 1 0x3ac7505eaeb1d0b528559c14ae0af70f7b87dbc11de0bef050fbcf75bc3aeb1d0b528559c14ae0af70fb782fbc143ed1f50bdab80f4131e0ca5059282adc2f5e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scCapC 17 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b28 : f 28 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [56, 65, 85, 86, 97, 99, 106, 113, 121, 128, 145, 174, 193, 212, 215, 248] := by
    by_contra hno
    have : (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 56 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h56, h65, h85, h86, h97, h99, h106, h113, h121, h128, h145, h174, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124
