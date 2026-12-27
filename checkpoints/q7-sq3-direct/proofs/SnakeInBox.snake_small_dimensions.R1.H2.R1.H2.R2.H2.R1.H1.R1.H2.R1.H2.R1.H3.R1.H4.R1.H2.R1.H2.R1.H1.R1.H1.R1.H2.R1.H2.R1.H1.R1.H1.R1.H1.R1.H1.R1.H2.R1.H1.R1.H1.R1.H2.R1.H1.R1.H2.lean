import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 91818818592899)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 114909770817673)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 13745439023113) (leaf 48929945346057))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751766697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322675) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043081) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 15504007363) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 140203773452495)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 141303956283609) (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4325687) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4309319) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4456935)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (leaf 38387613732)) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 39193231434))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 39998783592)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915)))) (.fork (.fork (leaf 5046837) (leaf 5046879)) (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5145195) (leaf 5210739)) (.fork (leaf 5227125) (.fork (leaf 5292669) (leaf 5309055)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 44297167421) (.fork (leaf 44834103871) (leaf 5472915)))))) (.fork (.fork (.fork (.fork (leaf 44968337983) (leaf 5489301)) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 5653161)))) (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197))))) (.fork (.fork (.fork (leaf 6161127) (leaf 50606170703)) (.fork (leaf 6243057) (.fork (leaf 6259443) (leaf 6324987)))) (.fork (.fork (leaf 6341373) (leaf 6406917)) (.fork (leaf 6349397) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x4a6560c192d0d0a38055004af929950a4c072a074781d880f5a07b403dc10eb596d205251ddd4a654292084490f32cb384597816600b320b3607b321ec516be05b21ff8929951cae074903b103b1c0f5a07ae03dc01ee4969a239f1b4281e0d59543c7a94ca8526039503a3c0ec407ad03da01ee008544532888d4a65429301ca81d1e076203d681ed00f70095f21d6b2cc494ca8526039503a3c0ec407b403dc4182a532a395c0e920ec703d702cbc0b30059907b321ec594d80eee657c210a8355086ce4290036781bbc0b5f2532a14980e540e8f03b101eb40f6807b82135929950e540e8f03b101eb46d188666034e835f8091286406532a14980a54052c039503a3c0ec407ad03da01ee08c7e2cd903c1a13750a000450025d09e6a55d22fb80b643ff12532a395c0e920ec703d701ee4205c8bff11cf81c310e1c8d9e036901c081c2c0dbe0244a1901171e4a65424c8395c0e920ec703d701ee4124e064a02e012b150aa24ace03c1a11403020c254445b01645577529950a4c072a074781d880f5a07b403dc0e96c78f529950a4c072a074781d880f5a07b403dc0da141e3cc26d0f074a656556a14000f068f1e6532a14980e540e8f03b101eb40f6807b884db052005af8ffc494ca852603950395c1d1e074903b103b1c0f5a07ae03da01ee00f7239d71247891e422ba368c4333033dc0d120d36034e81b200b643c5d11cf8ebc50df886fd46cf01b400d9c06dd03860377c1c4e423c4553031f994fc078361c18738c3ccc100509128b9f4320329950932052c072b81d241d8e07ae03dc8192842f4981045eb822d846e018a694ca8e57076381eb80f7007b9043b43f2a53021db00ee247c904afc4298200a1225935a8827020a010f0088004410221022180930071e0390039580e5c0736039d039d88f9206405ff88117093e8842a24fba21d81c8c895f029010609165e059802cc8399d0e64ca2a457702bbc205c870c4386a1c391b3c06d0036901c080e0c071a02c4a1629164e8594432c0197864f42d7c0b640400424421f818a6407e15b4621ff80ccc07fc0337019c00d120698034e835381afc0ff602be81fe41f7e8fef07f701fd80fea07f407f3918fc59b209c7026e213751f7cc44703f903edd1fbe07e443f683f5c0fd40fcf03ee21094115e848a04a301298094a2c685c19073042cd0257e057527c812bf060a7fe20b2f02cc016640b340e67439921cc112be49e2481721c311b3c0dae0232a15442335277c1c8c8520938f0b9f5ff8814040a4a046646d7236bd0db0901946cf01b400da40705038601c0c0dd404e264e502ef90ad20be70b290b9f42b0017a82c54ffc41c8cc9af454f815400a9805240523023391c9e872846d7236bd0db08d9e036801b480e1806e606ef81bf861ea0726565507249ff8816c9fd6d26a90e9807c189bd0b9e463fb23550bac0bae061b030dc0c38061d030f019140c8c073803ab03abc0fb00ba71b898117012be499007d3b1f201f3e859924c4c96c82cc08cdd17dc49674d5db25b4930ec3d50d430f969ff881df95934052007cb2f1210a480a46108881e810f54c96e082122e1811ee1b0c4693a1a550d2c8cc60333033380d640d5703513c258d498400a4b501df90a4125a2135e1a8648a33c230efd3ff107cfb25641f2cc3d503bf217f488549aa842900f9810a4807a045afbd3082ff01df90a4a050102d81245d9266494b2473287510cc4a2d3466302e18de6c2e7d7fe2051e051f8a5210f5487a0463309064481e91f3037421ba93e3c8d9e0369018e8189e06f6038601c600df40bbe426a242085cfa19017fe2042a0e90210e0118e06ce4368a1b511b3c06d2036a81b681bce06f8070b01c501c6e0dbe038d0387891cc909f028f028fc0f54c8fb0f410b9f43202ffc491e8851e051f81ea90f40b4834e90210e00d9c86d1436a236780da406d5036d0379c0df00e16038a038dc1b7c071a070f047cc213e46da462783138177c8c9e426a029f9471c16c091e2842a91cd34d5027121e59099848e650ea2331d45a68664053b01159537c1001445605ce42e6aabfd170c067a5169833180cec0d460487a243911ce05a1040f2213c5735233509fc0a8f23e4b06481d4e0faf23de07c8a3fea2cbc0b30059902cd02cd8917c48c324008257e45fc1c740e6a0e6663e307318633c8bc839e83b5e3e7410050912c8664234811b411bc092e03a403a5c0eb0074e474fa1d45915a963787e70e7f42901225108541527433121995198c0666068b034dc0d1206c802d90ffc485e68a9f02a801490148c074443a32c4500e82c2c5222f05b205af8ffc459b239d71237845746d1884dd4333033dc0d30069d0364111240ad0486a243a21c250e148d9e036801c500e1a071911ba040b8213e0744431f3111818cc1d1a0b588b564633017040e8cb7dd51cb816f016ee36ab34c50524052301d11888c1d1a902ac85a242eb217d8f8c8f7f03ecc85b83ea01ef642dc1f401eee43d590af0f6703d931f183d84ffc490249aa8443701b391b3e86d1436a236780da006d2036a81c080e28070a038d03878205c482b22ea8427c907e8e9e63e40750a41c01de90a4005b21ff88e75c22bb115a8f900ef64290016c884d63ff1187d11ac539b43e30028001e7563543d3a0912864045b702dbc0b7005b9075301df10fa487ce4290016c87fe239d708ae908f40f12845002b4016250b548631696f07c907c731f187c7d0f548854877c43e921f390a4005b21ff890bcd473e055002920844d6d0a0f3e43ca2b2a83c4c2d981d4e07d163e307cd84af906488fba47ef439a01d481d4e0f7e07d781f21208cc3d506b3afedc77bc12218fd884908fbd47d023f421d281eaf060a8fbc8e8e07b783d7987aa0776554521480198c0d3734910b5f82cf040045cf2ffc4081c0967025a012d4096c0e3e073b81cf40ec20ed680ef0469038ec22b82cc01664166c076963e40ecf8547c40082c6016700b00475b428e02a388f768fae07d7906480f90852021ea8ef7a3da23db81ede419207af2148087aa1dda173cbff123d522ebc0e58074a07c381f107f2a05201ddf47a3439c01ce483240e5f429010f543914ffc48f38476643b8108d97b5c05200eb30c361ff8814800a3c0a3f03bf21ea90f40850121ea895cc34c2227d5649210a83a408436021c0aa590d9c8d9f4368a36991b3c06d003690369c0db406e50374037781bce06f8070b01c501c6e06dc0372037bc0e140e1f038e036f80dda071a0384047cc213e3ff102d011b6988aa35bf48a3b1f0863381480832444e25ff891bcc8772bf980d5427dd90b648d6a12be0c6722e822b7c8c02474d45530154023e6c5d5436ea36780e2805b28d450b9e463faffc48e628bae061b030dc0c3c43d503bf31779153e052405230c2c48dc8c6e103d021ea908540f1644bb06c5d0d248664034301369099a1e5a173cbff12383a2ebc0e940f5707bf01f107f2a0eef639210ee5153f1b927fe2042a0d5421b390da286d446cf01b480daa0714037683878205c471402d90ffc4b3c42a7c0a480a46237081e691e8e878444bb03c7d0a7004cd0d32adfb026d41001173cbff1237c2259c096804b5073b81d841dac0770211b2f6b80eb28b5f7b4946cd237990f540eec0ef78de10efe4302821d92ef50f548bbe8a9f02920c2c40ee8c6e4421511b841dcc8b5f1ad88ee79ff88f1810b5cf9de7fe204390d54221b80d9c8d9e06d730f085cfa19017fe20c774318018c8193c8bbe429a8307c154e86594891235d84d791a6d0aa40a9f0280118d88d3a0400424431ad908d408d607570203c0918074043a130ee563d48676466301ad822bae25a0b6446b121dca3c5d84da3cba7fe2042a0d5421b390da88d9e036a81c501c3c0b5f235011a8846b4102e1f18463d85cfa8ef83204ffc417dc20793c690488634b8c7f8244231fd6162469445b3816d00ea4df7a173e86406318918d88bbe8c3e061f818800c420eae20c1216c88d088bee0e8f8fcd831ec10050910848945af8b364491e368c4333019b80ce00cf7067f81a040d120d1e034c01a740d904640078ba271c0ad0465812488860147742ace2325810591b3c0f564384816b10b54847a047f0170409348b97449b02ddc6d5604926143384d9ff8810a808721aa8443701b391b3c0dae0372837781bce24ae45339d1d8200a92447e6c21805567018f11b3c0416454b81bd80900146a5b823cba59b2444909bb368c4333033dc8c70acd95c5b078158b307809ff883dbc7ac6c3b942d724b28292029188c3c8e8e07b7869210f4487985eb1a34dd0d3a85ae06630199889c286b60687010a822ba8e5e8c388eae8afd457e5ff881d151d0e85b22270a10e43550886e18f521b390cec8cee4677a3678198c06640333036b80dca0dde0344036381a2e069d12570c4503a0410010910bff1040b0205c087a043e043f0124009220738039c90f540e44c5d522eb8c2c48bbe854c0292029188bd23d6f42d744e19ff8810e43550886e0367236781b5c06e506ef092ba2eb4ffc487729aa8436a21b541c3c102e1ff8a91782800ec9c723c1540096404b121dca10e5841516310aa0055108f9a1b751b7c8d9e036901ba01bbc06d10387117050e7041921cbf0b9e463faffc48b4c859a20c928cdd0bac0c36030e018780eac0bee164d27480483221b11249813890f548f1643d021e5909980538028a2441cd32c1f201f2c0f5e03b301d340f740f971fcbb0ead0854046222c78ffc416be2cd912378da3109ba8666025d01a74889236990f0d0bee0f19a16ba299514c4832407c8072f83d780ecc074d20c1216680f740f971fcba26bc8afac26b61f543ab4215115ac552c0b5f1b46219980cdc0cf7067f81a241a3c069d03588359c1afc06c822ae04888244216b88a64368c4333019b819ee0cff0344834780d3a06b106b3835f80d9039d7166c8137509b884ba222481e19138e44470280011408a7884a222a301e453706c45242288198930f00cc62225b7dd9ff8836b91b5ea393484ca36780da004f103760377cb84c122109249d8d049b016f05b66093f4296830bd0c1213d63b2c457609108b9e463faffc40bac0bae061b030dc0c38061d030f019140c8c073803ab02e9c190e0f965649216680b602c9a45f7014940a0225731164a10a83a408436021c01b391b3e86d146d3236780da006d206d3836b80dca06e806ef01be01bee0702038a037bc0e14071c037681c680e10109f0ed6088ac0b4005cd42e7217040b7444e342510253845dea3bc48a383318119caa9c4d81016480f54b1b10633031dd6b548a7e197f1be109110f977f153ff11e10a2a7de3041005173e855402ac015640ab4072d074b01d900f5807c003e28257c88003f8161a3a2cbc0b30059903df21ef1898c852022628778a261221d80c0a0501556d07786135816c816be2cd912378923c6d188666067b833fc0d30069d0364112890dba86de46cf01b400df80702038306eb988b2842a02e081375172ec44902dd01e1508a016260912c47a224781269094408b719ab216f008e40b9742e082c9d0e0a8d9e038101625110e0450157307859ff88227c0b1287024381a1c111b3c06d0036a81bb00dfa06f20dd721e410854426d026ea1e1509740500029b17098244231fd0b740b9742e0911b1126c049245c382538191c854842988297e227412250c808b8f024d222dc164e870546cf01bf00e040e160dd72170108540658026ea1629889204500f0b0b27445f8c6d02c54c3e8b3c41718116e08ff46bf040045cf21338133cda8218fe8a6646532467833b012904874e96c74deb7d2709810020800afc211cba1a150d0c8d0e4687a33180cc806660667019880d100d2706c70345c0d3a0678188a0c1e570a208f702a42121111cc0505040f2267c513cffc61e3c1005173e896604b7025bc1c7e0721039e01cf81d8c076503b6910680eb4c3965c3f09af220122b7c0a4a04894d0b81404137c86e84375236780da406dd036c047cc83048b2f02cc01664119e876a43b4222dc55c8126a1d9c859a7f1104fc027f015180eba04014244b0fc1082a049503ac039fd87e288760292816ca114d0fa43a750fa11cac07ac07b781dd987aa0f5e42cd40ae9ff890f810e400764076b81dc00eb2bdae82d13ff121eba15500e58072e07bf81f101ddebf9282e107260392c3d49ff8c10ba1e9210aa02b4ffc418ce43c64292884c41cfc0efe03bc105e50b34077945afbe77879701e407fe243bb475301df18376be4920c8216b80b34faba87720742876d3ff1056f8f925e5ad0ec40ef2859a20c8a16ba0c4506ed0f2285ae02cd419187afa1669fe6413f8869885ae21d2a3d7d0b34fa5286a08b2f02cc016640b340b3607c7a3e390e600f9703e48397c0e9a0f7621ca245750a40e75e87048a3e123c8923c6d1884740333092040cdc0cff0344834780d300d36034e81b2085eeba5b70a13ff1079bb0d7486be89ce0280011406d0a8a6710d5836b91b5e86d94290091bc73ae368c46cf01b401b4e0666037601c601bbe0df6034c01a74213e0aa745378c6cd0a908936053328f38617c1e1984da1e460aa211f3524881b750a400d9e06d70377886a642f50f0d04015ff88114218d502640e600e5f03a6bedda1a530bd072fd0d1c868ac2f40e9b0f7642cd3f878200affc459280520039803e5c0f920f5f20c121170165e059802cc83e3d1f1cc2f603c3211400a00249110d5909ac16be368c4333019b819ee0cff0344834780d30069d036410bdc1e6e8a67218ba12c823e6adb3036ea36781b5c0466445b08dc1b4cc1005173e86405ff8841311b5c8daf436ca36780da00da703760383c0e12071806ef837d80b40109f0553a5c2514de31b344c7826380a90893605df2105914cc8ade064fb1ee9c3a0791a1358b7043c8c1669fc5c10050912bff1056f908e46fd6423a4597816600b320b362141211a408d8046d0237024b80e3a073d03a40207c08240e7f43a8a3a7d09fc4285215990b1016be07414e138e75822ba368c4333019b819ee0cff0344834780d30069d036403a1970e90ad20ad08f1a84da3ff1029002d7c48f2248f1ceb045746d188666067b81a241a6c069d03640e14075901d127fe20bee081721c310e1a8d9e0368036b80dca0de706e7837b80a400b5f166c891e4491e368c4333019b80ce00cf7067f81a241a3c0698069b01a740d90428d44e70e96c74de103b02a42e1400a5a050d0e8909c703a0ada15152c3689074321d1970e8e1160a00074161368e868244a19017fe23cb545b702dbc0b720735075303b5c1ece064903be21f490f9c84fe11cf909a50a00078943ca2148074b68b5f1ceb115d8200affc484a08bff0301040b90e18870d470f236780da006d5038101c180da842544228011386dc2841642baaad69ff8811990b1288b6696f04015ff88fb790df886fd46cf01b400d9c070305af8148073ac115d211e81e2508a0046642c4a22d88eacb7043ca41005379685f2846d08d27fe20e9707bfbcb5871f01d85f23d08c108d2071d03a441829ff88f2d50e6a0ea607b3c18283a403a9e0c141005091289af20dda11a408d8046e024b024b80e3a073d03a403a9c103e041220c122e7d7fe20b2f02cc016640b340751474fa1d394320050120f2908010df88dfe46ffa36781b4e06d5038601c601c5c0dd7084f88b311a342e7d0c80bff1057ba40a40ad20bbe438621c350e1c8d9e036801b480dca06e8038a0373c0e3404e244e32427c132e8c7e431f23138193c8630135d0b9f43202ffc408a0368420e582bdd205205690c6b02ef96d0a870c438722a980a9c0d9e0369037781c4c07140376831f909cc0629432b04f485cfaffc40df88dfe46ffa36781b4e06d5038601c601c5c0dd7084f813897e1c1a2b0c7d4196429301ca81d1e076203d681ed08304bff10597816600b32059a059b03d990f628f5f4302814046d388dff4fd90cea069220b5f036a879041e8cb7d3078f21e651bae3ee54271234dd0d3a84cc6ab53ff106338f9248320859a815f3eae6a1b3ff103e48f6bc1cbe07c807af01ee83172d81e1c8c077c05af0ffc479561de609f83c7a82f284fe20be23b1c0f5a0b5f7e0b3b4e42aa01d960b6d05d082e0416c476382d7e0b4d02bd0b6040a403d6c16982aa01d940f5a0b5f82470b5f20b3afab9f6dcfab9f82c38f9f23c10010910bff12094a205c0878043d043f01c740e5a0735039c8100c101c0e5f60aaa13f882161c8a7fe241500391221d86cb2f926135e3ff106338f9dd278a05cd42e72ffc410dc04390d5421b390da286d446cf01b480daa0dae0372837781b7c06ed070f047cc205c412a454f814901c9cbd140723affc47dfc0b770398a7d45495c05c21ccd3ff17cc1411d427f0fe1c8246369a42903cf99ff881cb80e940e9707bf81f11f494ffc482288554039701d281d2e0f7f03e20f9a4777cffc48212beae423481c781d2c0eae073f21d3510ec0c677c933f872058b04090e3c0e464292821d9f93cffc48164c0fb423483a981d5c052568e92aaa4633814940c0a3e950200a12257fe2087602808fde108da046e03ac103a90a3c0a3f524140d35a310ceb81d3e859e148b103840e88c0dc1d0d3ff1148f0eb200e8cab0b0ea30c7f4297011d054dc85484306814e014ee34cc191d07416060902d1154c05b21a3103a7d08a0059e023321144818407515ff887ecd0df890877f6d161a2b970b9f5ff8836b90db098d646cf01b480e3006ea038b0427c09c485f4221111171a310e9f873f3e9a839801d35f51c2b7c80ea0b5e20501029080ec0eef03ac839f80e4407767d050966071f83b180ecb018609fc409944b3038fc0e780ec603b2b69a820022e797fe2408542aa015540aac0aae055782ebc0e58072e03a503a5c1eae0f7f03e201018081205d27ca9040045cf2ffc47d288967025a012d4096c0e3e0390039dc0e7a076103b203b5df1c426be03943b581efc1d507f710b5e2035a1ca40e9007ac07b3841459c7c100180ca8816040b8f99d09f81c967fe23e472030a155202dcfa6d7cce85f805fb0151838b0faba0e5c074a074b83dfc0f88fe567fe48adf02cd1012880868966071f81cf01d8c076503b601dc6014414980e540e8f03b101eb40f6807b880514000421b010e0805e403c43e281f62013d00d10aa8072d074b01d900f5807c002d83e9fa013a2d980e6a0ea607b3c006821e01c780e400e56039701cd80e7405b07d5d400b2010211a40e3a0748075383abe00341005082c86ce436a236780daa0714070f100150b5c400403cb01e380e4a04005ff88f91c7cd2840d18fe27845f4dc30d80e720eae07b783ebc0b60a7fa7fe2aa8e1dac0f7e07d707541f4dcffc40ef00eef03ac83bf81cfc0722077b839180efc0e7f03be01dd816bcfa0e7c903b9e173e864042ee817780c0c0c0e0607818200c98064d0737039bc0ea8075503b701ed40f8407d503ed01764176e3fcf4597816600b32059a09db23e991f3c87ca44fb813f823e488760efb116604af8ff2dfe4cb251a874fee10bfcfe220f948c67156222fb858f0bfc1443b0ed343becfefd0a4afefa16befc36135e3f4442808db500b5c3f301f4d05b07d37066655230b9f46ff237fd1b4e06d507170375c0c7cbf0e338b064042b407439166e06fc437ea37f91b3c06d006d38383c0e1207180381838b80b4031ed064f28d190cac0cae162d34f503bca1495fc542d7c7f24095f7d250b2f02cc016640b3407bd47bbaf69c3dd42d79f4a41f286c0e1de616bcf99e0aa80e5e074b01d300f5c095f05af8319c7efab69a7d3f3f0d44d7814947cce2ac44200a2e7d17dc3f4442ac015640f820f8603e301044104c05da02ee03dd90a0205b20244a2bd90df886fd437f237f91bfe8d9e036801b481b4e06d5036e837380e3006e6036c038b81bae11f3084f8454109c48c7e5a31073190f78859e10c40233d132e84a804ab0285c189c1c30135d3ea345cfa190168c42a791bed230f8187e0c9703e82610c0a02059e149621c510e2c8d9e036901b380dbad1ee0b3a1fb3437e21bf942da8d9e0369012c85594ab6608028489420a0110008820e6f073b01cc1556e2ac442808d1880e64859e0233236b90db08d9e036901c300dd406fe0271216c839962e7e13fe62ea6d343e67072303bf80ef0077d073f81df1f3d4395c0e9207ae03db01ee47df8369a1ddd0b7609e285ce84d7814947cce0f5f4302821d8558885b21a3101ec5675c050102cf0fb947dbc0af747b3254cd6822aa8e03c1a2b5c15acd0163f6433a81a4883c791e8c878355790799859bbaf183a703dd9f4ec1005173e896e04b781c840e7c0ec703b683b780ee43eb21f58a26bc7cce0ece42808ab1117dc04e0437421ba91b3c06d2036e81b6023e60c670292816c80912b46203b421678222e2ae40467a3add093488b7153aaac2c3b54fac06d341d6a135e3e67342f04fc027f01d747c620790039303c7818ce3e9a5f410fa880e9cfa761e5c0e8603cab7da83bc2fa08b37c1f281f2efa5a15becc161dfc077d073f81df1f41c1f25f4947d01b7442b7c0bfccc1608008b9e5f348fa0d0aaa0556055702abc080c040902e903bbd09fc3e541f3e87ba9f4022b7c489ecc167cf684fe03bca319c7c62f9de18ce3e701f3b8da683bccf2d50a380a9f02a8015300a480a467adf042a1b4d01de555888bee148ba1471302c26bc7ca2f99a15bed43618ce05251f2fa18147c929a7242d91665820022e796c0e855502ab02ab8155e04060204817480f74be5218ffaa0285f72b9f827e0151818ce3e311f2483c7c0f22a44f64af0adf6fb508760f23040045cf2103812cc0967025a012d4096c0720073b81cf40ec40764076b81db80ee00405020402d7c7b4807595f17a10a94ff46904880c319c0a4a3daf5391011700a023dfe1ef621510147e051e03af23afd7b66be10435923599405c847202de033180cc806ac0336833f81a2e06ae059f824fd38921ab7112d1bdf1b188f6cd0d648d6646b3a33180cc80666033d01a341a4e06a60355036381a2e0cd61ee62a509511047cd1d6c86dd46df236780da406e8036881c3834c224930fbf01d710ebc8ebf429c0ceb8d32cd8c438362aaa45f70f7190d648d6646b3a33180cc80666033d01a340d4c06aa0356036380cda0cfe068b81ab819ac0b3f151d2f7207b98a02e4239016f00a642a200d5bb69f824421249129c04a67b0904740d2236338ac22572c28241a74066301da51d9e866c068b041310b3834d51248886ac48c82493075b21d790a5c71862b961a7403b4ac82c767cdf683b342cbc0b30059902cd01da51d9e8766443b0868c0a4ad8b2091089af027f0f601165e059802cc816680ed28ecf43b32f60d085405201352a1a151a1c8d0f466301998199c067a03468357c0d3a0d67033c024396d1c049244a38251813dc1d7218ce3c5b454fbac5964a014800eccbb8f45f7017f47aee842a134fa6a59e2da2a7c148c0ebf548b09cdc6cb6b2280ed30488463faf58c7ab88b6702da01cd00ea40f7e07d703bdd09fcdf760e520e8e07ab83db80eec84fe1d7c9a48824422e7918febd2842eb018700c3c073803ab01df90f5487a0427f016c87a5a233745f70a4587a720492447b814e434e68d27434a21a554e6e0cc60332019981f4e86761177a331c0d02da0208008cf6467ba92050cc80666047301a500cca69e608e8248f1240aaff8597816600b320fa75e300f9f8200212217a228817021e821f80e448e4e427f016c87a308b2f02cc016641cccbc600e633d140723aaa9c78281cc60a5c09761da004ed9e87213f009fc3b9e08008b9e5e7c22cd879f6855502ab02ab8155e074a0203010240ba405d40777ad8d057f0086613fe9be89532a39f976b8c7f20800bcdf4206839f91d0eb1fc43a2a16c80cec8cee4677a33180cc80666034401ad81b1c0d17034e8c45022ba0740555383a790b328836799e0eef03baa16c879a82aaa5e3482fb81dcca73715858ef68597816600b320ef65e30077a9e660e75822bac3ba08008b9e42aa82abc080c040903cd23d1d0b643cba023a0706c6f0cb68f42cf08e7c11ee2beb56e90b2f02cc016640f7abc601eef37eb1e2d83bbc0eb20722073f01dd80efc05b204af8f19478f63c89427e827f8150c31d7555381de908008b5f0e0d853bc16ec1a745b5a088ad0d648d664663019900cf406800353019b40d52057e1e45020796cc2a0d70a8cadab19134dbc02004f1fd0b002ac445af81678473e2aa707732f1286afe3bda0ef4aac445f702d7da31415183eec851e156228d6846fa077545f70319816be3c6a42cf08e7c23e62af55e2e8154831f4d1883bd4aaa917dc34621553877a8597816600b320ef65e25877a9a4b0924443568e620e28aade1c5d0b9e463fa13f8784285d605d7019180e7007561e2422cbc0b30059907d3a3e7d0b64239f1df62dfc8817416c8784e0f9f44af88cdd17dc052002002efb01f4e8b5f12478173555fe8b86033d233d90cf8a4815169833180cc80cce04738549c0cec0d5606a782079121c857d04278109058f4257c0a40f08e0b9885813cdb0b5f12479a749d9d0eec877b4095f02002148076cc3c13420681d010b643c1415538e9e89e29a74820021221780a8817021e821fc1c8e85b2155381cc516ec1a7448ab217e4b4a41001173cbb4e42aa82ab8155e0406020481e110b643bf915538f779dfaa69d116be2bf857d7048845af869d11accabeb4332012280cda06a94f7d0b9f432022cdc0ad03af1437e237f91b3c0da7070781c240e180718071701680213e234658f6a38b820022e79081c0967025a012d81c7c0e7703b0810200baa0eb644af81480771e8bee028002d7c0b64273711d501da51d9e95335b0921ac9198c05c2033d0349c0d4006aa06c301b300910a9160567012494f0a053c34c7040045cf2eda5081c0967025a012d4096c0e3e073b81d84080a0ba602ea8ee6d12bc04b002a2845dd0cf48cc6033603458e30c148016be363119110ee3d17dc045c12e683b3d770a859e06633b8e8d1d09b68336034580d6414120ae5871850ed2852e1d64075e863fa19e80d580d8606c701b302b088d664332019b41a2e0d3f035701b0854400abf06472edb854ce1c615b2d818b40a8219720a6005bc02390632555f218960a40095f1db0a1ca41d1c0f570d24245955454100176ac840d1dae02d7d8fe419d919de8cc6033301ad81afc4efe080084885da7a205c087a043e043f3b279da60ab1116beb2a208008b9e42aa81558155c0aaf0203010240ba405d405af8d8d0e10434591a2e8cc6033201ad80d7c4efe080084884597816600b320b361d8322058102e043d021f021f80920073147332eb181c8e895f029001c9518febb1b435b235b91ade8cc60332019981a2c068e036437d5863fa4574761a8541053b8ec3d0c1a0c17064726ce11b1e91066d2509df482e8c2f85cf2da2c0bb0b691468ba19900d7ce22609108c7f5c6e8ebcd149c0a4f074701d841eae095f029002d7c0a908d37434ea33180ccc06b608aeb68c9d620eb99d77415f115ee856069873aec03a83ae89d7503a79d744eb180e80095f02903ae38767a1da5758c3ada75be3ade5d6daeb1877fceb706e34aaaf1e1f3ad907872140139bceb180f080b5f1ceb045746d1886660337033dc19fe0689068f01a600d3a06c81c3a01e010b6429cc3f67050010d5aaf09d2e8257c0a40074203ae01e490910baa903de82d7c48f2248f1ceb045746d188666067b81a241a6c069d03640e1400f3aba6f02a4214c07220124a1e3e3a881d4a0457475400548434ea199816beda320910852e029802d7c6d188666067b812490944078c42d90e991600c12210d6c8d6f435c233180ccc0668033b034dc19ee0ccf1ce8054882442150474de861608aea1ad91ade86b84663019980cd0066c033b034580d120ccf02720549c09dc89df44bb81129126c09371cf2090f85af8923c6d188666067b834d80d6206c81b558e12d6d60dabe0db0a3c64369015a40ad406fe1a5b857c9c798e78dd2d414816e0c1001173c8c7f44af8148073da8555055781d28080c040902ea03ddd0f7a8b5f1d0da29bc0a700a76053b83d1d57d63a2306472327c0c1a0b7705cba17047472867a466301af4617c122109128492449b011c84da086ae46af219900ccc0cee067f8365c6d1eaa8f423d0188873c011f31ccb2126945fa36ba09108d8e4364a33180cd006ad033e89b402494122118feba0202a4234dd0d38b9594663019900c1a0d8606c701b300d5c0c8e53680915c200a865c5c86a18b5128c04cd1bf8225d9667c122118fe852e0298814c00f34b91002492401519ec867d4663019900cd006bd066f81a380d920c8e5a78213a8617c12215b82848c0200212215b82846a046b0203dc4b416b906c418580bf20bf773b50640436ea1b811b3c06d5038a399884af81480739ee75216be06b856521d96824422e791eee0e9e720f152771f5040045cf231fd0c80b8f71c84a1554155e0406020481ef516be39491cac8152114de0538053b029dc1e8eabeb1cc9224d80b780472136822e5d0d5a86ae46af21704198c06640333019e80d1a0d8e0677033fc1b2e0c8e4487ada3d551e8c9f026c011e80c44399546cf036b80e283996437021b541c6c109f690911f3704d06dd08f9847ecf93c122118fe86404802a1249198c0cf7433ea19b00cec0d16034881b280ccc0668022501a400d9204f0560283239097404d903cd2327c16ee06544487a188811be396946cf01b740e303967484f832790db08630036901c5863bc379c3e1ac7460c8091f30e232c7450aa4054d06cf0287d0e3006f4464f21b400c60071518ef0d37434e233180cc8066d068b81ab84da0100542250128809e085b204bb08e7c58021e6a09108c7f4320215040a5c0531029801e69722004924802a33d90cfa8cc60332019a00cec06ad03608337c0d1c06cd036481894115e0c8e45a32169509f4865a02e40237c099804d8026681971121c8f474315011e8722c369642a901528146e86f646f7236780da00714038ca57586d7236780dba1f2348f98227db54c1288617205b25803068006c301b305caa68ee09108b9e42ec21ad91ade86b84663019980cd00676069b833dc199e15271c7ca14c0ab74152114ece3da16be7162091095270f108492820022e7912ce04b4025a81020718a052010d129a950c2c38e14663033780d1a09ef427c229d8457c19b01a2c04ee42982499820022e7917dc102e438621c391c3c8d9e036901b541b5c06e106df01c680da838bb44b3812d0096a07611b7483ad90eb8a1a2463fa1a150d0c8cc6033201a341b1c0d170e248a88c6474122118feb7f51c5122938149e05290747024586dd2095f029001e093490911543c7234dd0d3a899e066301998215486620687025dcd18c10010910b887423502358101e048c1b748257c0a40074043a122d7c6d1e86764677a33180ccc0cde035b035f8115e388942a08497da5942e796d16c6ea12be05201c1ea2d7c6d1886660337033dc19fe06890346034780d300d36034e8359c0d90385356e08100109108c7f44e38e1840a908a76053b81249191c847105bf0da7d127e8678444b23338086008375f870488463fa297c14bc0c8e4249261e5170e0946166c811d05c18b68f571c15279c280dba477fc14e583cc14b86228384b0a9137f6129f0837112d0488463fadaac172e8cb704a7053d82442b2390a7004cd1c0c2b1a113dc84a659a311f31b7482d7c6d1886660338033dc19fe0689068f01a600d3a0d6706bf01b207056078056e0878c9c0983c3d138e0eff5c0e21221091285411b55829d8092489360239012696fe224fe18fe85485c0c23298617c122118fe8c8e453321229a784100509108489463fa19015b820792557aa15341e4cb7fa02a4214c40a600c8e42492196809440c9e424d2227c16fe04654250a22d91ea431fd6d560b97465b92609554ae0c87bba1ef50b640568591908b7492d0538026681521434491730d3b0488463fa2d9c0b68073403a903b581efc0fae077ba13f80a40095f05af8dabd172e915822bb09af0292818146dd034146fa31879157a0c8e827e013f477fc140409108c7f5ba222cbc6ecc05b21bbd8257c6f528b6702da81cd00ea40ed607bf0dbd4208c86b246b32359d198c06640333019880d5c0cd6067782d7c080096650e7b81e7908e8368f45a3a243d108c041a0a7904358200212216f34843d021f021fc0920073145af8c89834e886b2466306a840b3a399a671e0b5f020022e792cca1cf71bc30d1d112ce04b6073b83b3d0ebc9c3d1b188a45834e88474051f86909b2241001173c8555055783ddd0f348b760d3a211d01acc9a7a168f0b9e463fa1758175c0c37030e018740c3c0645032301ce00eac05d105d381908190e0f9f44af88aa517fca4381aed04fc027e827f8151e0a8602a3016740f2c0f2703c701c941e4c875c03c9216c81e3e375403a036b492320cea02cca3470057b22b5815ae183a48478684d138c85a805a7816a40dd08d9e2c9f3741439484145b09cdbc46e18095f1b8c0dc6808b805b21b9aa3b3d4e44372d1b87b6ec82d90dcb06e1e36ec5b9683ddc0e620e9e680d060e357704fc027e82a180a8c079245af869d11ace966519d1819980af88cef1a380c7f00f080e471b5a0f0f82cc016643e643e9d1f3e85981b89816c9b89413f03cb46aed0c1c0f16525b091902ccadba609108c7f45b3816d00b6c07d143e6a16600b64095f02e621ac90d688cc6066701aa81afe36f603c42cea015ee8ac70b1b04fd4b9b051e051f83d3d47c01e7a0b64dbba105e0abe0b0b056819d18af783c20391c1d6cd3d623e6ab9616cc0735075303b5c1ece0f7f03ec36de85cfa185455c42efa12be36db42cc2a74953a2dad56d98b6cd1b6a22a180a8cdad2354495cb4306030580d649a204663361d84ff36b19b59012212b968b5f0e1e81ac91accb41146630199016ee067a035301aa80d6c0cfe069f81ab81b2c057d19ef01249398e1e526d64ab122b968b5f6cf104fc0f291a052b97053a372f095f1b46245485cbc61542004122163aa31fe0c808dae46d7a36780da0071803710327916fe455640e817620800893f587b090f857ba40a5a61cb2a15554153823e6905a13cd10254e2322a5846e21b7a133c13e209780c1713bd095f090d048842451e4b8332a44b84cf0453d8dc42e7d0a30851a42fa04d682802df682610299c0a1a9a3e138d040042442121908300471040f212490844c7c60d648d6646b3a33180cc80666033d01a000d5806ae066b033bc09108b7612a5a2cfc41ae049245c30d8846cc20b47455f34bd820021221108c042202432253cdf4c19e81a4e6a9612be05b102908d04d6c56361105f7817e82092a45f06b7a10d40ccc05011a05a1b2055f004740bd7a39994baa393a0d648d6646b3a33180cc80666033d01a341a4e06a60355036382a320d1703490335952842fb9631c1a341b1ca89e0d2286924663019901acc56120a02d33a0d648d67435a233180ccc0cce035b036380d880d7f69d90400447381208559210d60910a9140244231fd0cf40d8e0366054640924b3f9191d07ac671f255135450669466b2335d198c0666066701ad81b1c0d7e0362b4ec9acf210a86a1e0489432021d3412be35a042cc016641f1e8f8e42808d3dc086c04380e90295cc696606ce46cfa1b451b4c8d9e036801b481b4e0dae037281ba01bbc06f8038a01b701b9e0def03850387c0e380dbe037681c680e1011f3084f87fd50b4035c9422806e0d09cc08b7024d214d8470a8aa74ddfa1378211e8cbe062f815b42fb41e190f22b5b1079bad6fc18ee863106330c6f0135c26fe09128b9f46378313c6b548bbe556401714184e05f642d6a32fd09a804a909030a3f0297011d0121eb4b2430682ddda45412250c808c9e4313032bc189c34aa156402a9d2f64150255888bee54f93597425802cd86a1c074d05af853bd9d4c257c6a9e85ae1ab98d4380e9a0501156222fb86b0807865232086c468c40f8e4c338aab933b08451315b33ae1a3103e396afa0f8f4a99aabf9a08c924444e021ab03c8a7df8492607a54f2083cdd0a7069920b30059902cd03e3d1f1c874d02808924444e021ab15570d3dc0f2284e24fbf0924c0f0c84cc03d2a79041e6e85380d32a34dd0d3a8cc603330198819bc067a0346833bc080084740df5ad4a8243410016a4e859802cc816681f1e8f8e42808924444e021ab15570d3dc0f2284e244e327df84926078645af81330097407a54f2083cdd0a70047402970699568f40d375a5903318121e8486466f01a34108c08f704579a189a8701d340a022ac445f702d7c675c346207c72d44d40dca9160b32873dc1e6eae720d32aac2c207c853a361307865232086c44a9caaba0b340b5e1982a2fb80bf00bf60d5c21ad91adc8d6f4663019900ccc06760341034581a6e0d4603590337c0cea068e0350833dd9abc3e3954ee3e3e15be34744597816600b32d382080098795511a1094457c2e7918fea5404824831b969c40c8e462b01761178e30be18fe8650185f34d84827a91280e1c86d206df0140423e6c73a0a02087602d933d2837421ba91b3c06d2036701b740db0cfc20802b4a7173f040046c721b213eb08cc60333025fc0cec06652e110b9f42b4815a8177cb4b708a6870c8200220790cc48cc60334819d8d5941005173e856102b0108b82d7166e863fa19d919de8cc60333036380d3a26b1191d0b9f45df2265ced5495cc492222701a50213890ac205602207040145cfa95cc4922227004e32d2580af4856902b5163b837f285b50da404b2036c2ae4837e237fd1b3c06d5036701c301bae924e14be0474051f81890121eb4750ca9113f18ef24191207a47cc0dd086ea46cf01b480d9c06d855eb047403120cfe10a14a4701b2f1abe1b2d060504af8d05d16bed19268d209c6555da2618130e070c55718ac685cfa1ba11bac9a3045eb2a9495512d0ec37be0b760d3a255a00d648d664663019900cf40680035301ab00d6c0d8e036601aa40d5c344e447382af888c4100109108b9e463fa207968780c8e55338a4580924853c047b0cfe4129e85d8422a817800bc4c8b60c1818620800848842350235811ae04040407816c8173c8b760d3a26ad51acc8d6742a201478147e0664033301d151d0e8683068b81ab819ac0cef11f021691090a89ff02f0810d50e8084c103070223c2784d0191d3cb40c02d934128290b1e78b32b3f7863fa1ac968008cc602e1185882d91e438290816c4121eb1e74d26867699f1aac48b6d2423c0ac009c64d29857c85cf21ac934a08cc602f001a980afa589e0a78719a16eecfda67decfd60c48aa3e0a02059e11cf840a4345411f355eb0b9f432021bf11bfcb3a346cf0369c0aa4070c038c038b839ba31fa387a0b5f0ab40cea467aecf6a18fe8532191007d914314a4580b641ff567a9165c45bb8555d542c1404679c04015558216782ccaab0e0910848958fb854cd0d648d664663019900cf40688068f81a980d5406b60366033f81a2e06920249215f409440b860e6381390675e31f808f9812690f24859e11cfaae48e3c9cb0869ba34f9198c0668035a95848a7929fe837e237fd1b3c06d503672abd85cfa1bf11bfc8dff46cf0369c0daa0db7070781c240e18071807170375c0b40109f063f2271909c49d0039d30488463fa1498149c0a4f0294014a41cac0e8e03b083b181eae07b507b703dbc66c0052519bca2fb80c0a0f5e45af330599b603d7916bc330542fc06ae10d6c8d6e4663019901a6e06840347335b856f814040b6416650d3908a8863ba079843d12147812be24320a91059802cd091200f64a6981ebd095f02a42147821c41e3a12becd56668e122209108c7f42e7217350b780b7605bb870fd36708cb702e102e1c6662b345439683a582494122166780492421e01c741c7e072a039a8917d99741001091084690235023580e3c073c074783a98665c8867090b04884391039f8249410010910b31a1993a10f810fc04f90e4b0400424421249101e0e9e43a8222bc0a4a0501113801d0909c484cc09f504004244210a866260492423502358242c10010910840a021e821f80806080e159202b3c09820ae64276a16840a88243e08008488592ba14700a8c0a8e02a10151065e2843e043f021fc092004910246845580b9c85cd45bb8c831909c10010910b2cb4234811a811ac091e048f81c780e780e8f074b03a980ea80eae029001478147e0e7e43a2a3a1d63d60e9e430ca1af51afc8d7f466301998199c0d8e067781ad0090a842a02808c82c55f01d426542235b0244231fd656a842a1562214980a520e5603a403b180f580f6703da83dbc0a40051e1651a1e890a02244363bb2a9e424422e7918fe848e0322018650d7a8d7e46bfa33180ccc0cce06af81ad80d4806b402ec22b9d63fc173609108b9e463fac964467c23d50823017390b9ab287460b8c9150c348529035ea1af91afc9bd50663019900ccc29ee03368345c0d48325d0ae9048845cf231fd553c8529076301eb00f6a0f6f0247032180c88078243bb227fc64d4061a4c2b018240bc807b042ba235191a8e8cc603320345c0d78240347ef0400435ea35f9198c066603310357c0d480ae742ba217110aca055e103d0bce02af013c1093c112a0c32aaa00d7b0488463fac93116ce05b405cb21ad1199c0d7f030ca13f0793c122118feb23145270293c0e520e8e647d0b9e460b8186920be8d7e45e701998f944414412be0548469ba1a75198c06660331033bc0d4821d40487ac7f44874c88d09f804fd0547b22c82bf0584839281d0853fcaa1f43a90cc6035915cb82de818302ce2173a6408c87e0d7ab20837bf0b772be332070200212216412843e043f021fc091a320c08ab0257c0b9a8725430ca1af5198c068d06af861e42e24412cd50c86ac34c289f622e8c81a357445de16eec81622eeab1212beaa860c328d7e4333033bc12bec7f234721a920ac817124a0e100208008488423502358243492d877fc36390d928cc6033401ac80cfaabfe170c253e09840a672e130c9e42e28317c2d542d79551410a810ec1e441cfd115602e7217353712104b063fa3638191c865108b406198244231fd0a5005290747090f83bb413f409fc3b9a16ee05bc0647214f0249436b81bce1f52209904014244a8684209e87cc438621c391c3c8d9e036901b541b5c0dbe036a0233d08d088b6045b90f98200a426c5cfc1761182e30be0d0a0d37035e8b7d04db41824617cb3350c226af60c8085360553a29f809cc0c9e4308915196640c644632a89ce18cbaab11165e059803e621f500b6423aa4d542bfc50d9cafc2029b036781b5cc34e1f1e859855892ac442cc03c3d59543c9a630a07d007c721674613c848844e70ab115f843079425101229846c167062d88f9758b7227380910aac457e10c1e50944048a18a5812252098a3ba06d7a12690da0053606ef8c23c470a84ba5c910f1756550f2e95622bf0862a8301558b30c2e4826410a8472e86854343234391a1e8cc6033201998199c06620344036381a2e069d033c0c4502950c1e6091089ce02280c1e50944048a029c8c4d96286842a0d5428e5d5d9486ce4228836781b5c6e0e0912a1ab08262ab544774102e06d7a12690da0053603730377c611ec3d60912b12642150413147740dae46d7a1b6509348d9e03680369c0a6c06ec038c0377d88b48e5d5d948d0e4228819983706a36f034e836b90db2854846cf0369c0a5a06ec038c037d8213ec43618fe897616550699509c8053a15100c8e863fa1901154e97094537812e809cc0791427a213340c2209b648b7832790d0a8548432d0331814be6162153e054c029202919877420bc44b41005173e84f444f32184171bc1b941bbc92ba5588ac940597816600b322c78180eac2e00f7c07cc43ea01e751e9c8f8f57e10c2f461a604e5437621bb51b3c06d202d901bf00da2070e0d54239882442273808a01117583ca233908541aa84245014e408a206ce4368a1b515d940d9e036901b5409ba8dde038d03879823c36b91b3c06ce0d54016c91cfcc169616807a4183e07a6985503cd860f81e720dd886ed46cf01b481b5c06d10d54102597e10c27409ca86ec4376a36780da40dae03688baf83550102517488f0e82442273860f284a202450c23d0f788450181b8233908d0845102150c1203c84c1f00fa030861840a36b91b3c06ce038606aa1578c227830e4844d11daa21b91de4233908d0845102150c1203c94c0dc204aa409355104884249211c414bc3066181b212f4097c113e026e244550d0a8686429d033180cc815e40336833f91b4c31fd2a4e8430033121995198c06660336019f81a6e06c8044b305187c723cdd0f4a8f76181421140609c842a181b9025849fa152116fcac3260708936181b8233908a2079157652e2085cfa1901097404bd025f013d5227c0610030884455177c8c9e452f817b40cb46ce260569e6f1b5d04dd4343234391a1e86640333033380d24069d033c07d1c50741225119c88b720b704e543c321bb112ec2caa1784a367808e20dae180a210a8812cbc985ff60f8e47c7a3cdd0f4a8f7618078b8b83c34100109baacb34342abe1c687c1005173e89ce02280b7d55b6604f442f50c001107e236844cb222d80dcca3c73707048951dd0126909442fba0f232f9744e70bfb00f7c07cc43ea01e751e9caff102d923a98437010e4477884a217dd0f2697f3abf600f420f3617f2079c83d203d580f4c845016faab6cc09e8860917ed221b808722e531655a3bc91d4a16b9233c1005173eafad10b68bf3d0ab0055902bca31d82bd412254774049a4251022dc5f7408cf46d7236780d9c070c02d92f2d868784dd833d233dd198c066603428199434629527472d048842668b23914bc0a5f02492705919ee8cc6033301a140cca152709b904014215021b808722fa011de21059116e06ce46cf036b837062f540f25048945cfa17680f78adf544cb2b94c0dcaadb03707040057a8210a810dc043917c021e151e6c87a45716ab2a85e1286854687ab2cd08e20cc60667011200cc40678040f211f0242410050910a3bc420b212880d9c8d9e06d70bd5d5c5a86854343234391a1e8cc6033201998199c067a067f01a480d3a067802492787c0a60054857af01e751e9c89760238828390a221212116e08ce4443824fd08e20f2f5647078c83c0a1e011dfe84cd16472137114be8e2a08028b9f57942bd1d0ab0055903df285b40b6415e65e8005b21795abc241e1c8f17178c8f0f979c03c391e2e0f0f50b6886ac492205b2473105301647016c81e4ca16d1797a36781b5c10250f2506ce038603cb847301e4a0f42079c578c879d83c0ab7043c6c1225124c093617238ba6c5d4eaebb17760bc600f480f5607a721e99473e40965ddc046846d721b611b3c06d2036701c300dfc2f0a578481e141e1c8f1747310f365de104004297025d859542efa1716ab2cd0d0a86865765233180cc80cde03368421422c4549d086006624332a33180ccc066c068b01a240894457a0f4223980f39089f17490f0e82150bb91110e089f078721e990f38acaa59670488576a83cbd0f02852e1716a1a151a1c8cc60333019e80d3a049242a4229d83c6cbb411b5c8d9e03670baf8d544233908a22eca171681371099a3bfe091086854687a3318199c067a0340019e00924ae55447b8172448741e151e6cacaa0f21040145cfa8e155c688dde46efa21b81b3c06d00367036dc0e1206fd0d54212040ab00559055b015e10c7216b21e6e87a543c8a1334591cacaa052f81e19382cae344663010a8dc0c12e85ce22e971718078697430ba4055c80f0e43d321e7159541e4a173e8daf436c21b400da406e6037f013250c0405ec0af904014244210a8107e04dd426421a151a1c86e54663019981b3c067a034e81b3809249aa843c2a3cd90f48853934cb089e172522d7c5cd6842a166c84dd8200a2e7d08d08dae46d7a1b611b3c06d0036901c300dcc0ddf037f045450bd409964208810800af8902e43d0ab9047ab414e411ee253e173e8dae46d7a36780da006ce037306aa10bb4265a1e6e87a545afae4182d70b8c9097405b2079ba1e950910acd9023a068c54902066242492331811ee5ea22f60198a132c8bbe4210247a844f042642344b8a90b640f3743d2ab2a83c8c137109ba897647112e2802d90f8e844f8b3640b64078643d2a426408d0ad7e0f2304cd09b9040145cfa25b812de04b8025c81cf01d8c076503b603b780ee20772020802ed85bfa895f164a016c87674100118fe84dc426ea24390cec8cc6033101a001b1c0c8e429e01521129e9a6735d92d9816fba12b4152c054e02a82d7882902df382ce111696d9acc59669054884af8ab1159280b2f02cc016641d9c876a43b42b7a10a00b70e5b540b5f166c8b715113e2dc343202b3e55b5c8536021502a5c13cc84dc46ef2377d0de086f143aea13341b3c06d003690369c0ec08718038a836d81b8c2c90063f2327916fe0c4e023c04a196e1a11416df43add0eba8b5f12378b36567d4b6cc13cc8a9e05370299c5b688d9e071301c500c5231fa5a3a122609128dde51b7a3678116e69de0a6c238546ef26cb06efc15300a480a46075f21d81596a0eb74228027991bbe86d006d781d75222e84cd02150137116beb3665af8851c054f815400a980524052303af90ec0895f15622b25016be059907672b3640ed0acb5075ba114013cc8ddf4368036bc0eba91174266810a826e4b589095a0a9602a7015440a4011f3425901b750dbcaac446cf01b400b3206da06ef0379c1bdc076844778b1e40a1a076043aea3af95954b31a0912852004af8ab1159280b5f123782cbc0b300599076721da90ed0acd91696a29bc0a92054a16a38b3ec1d6e845004f32377946de8d9e04ab1a77849b0227c4916054856a003add59c61d760c80acf951c2a10a815de0dde4379213711b3c06d503aea1c600e0804cd03b0229f8193c8b7f03088b17967ea10a809b8ad0803aeab3c0099a0eb743b02140008a02d20429b2cc48244ab4611b3c06dd037b01c60093488b7598104894320236b81bbc0e26038a0233913cc88b7054f029b814ce049a431481b81595c18f20a5a075d5671813341d6e8760428001140598689e64b1186f9967c83add0ebaace359e105000228011a11b5c909946cf022dc0dec07185981040056750549c346284dc44bb9aed863fa19890cca8cc60333034dc0d90498a173cacd204db268c5133c0ccf433401ae00bb08c1748cf06854687a3318199c0662033d019e123442758617c137155de27ba1a3e0d27495f0489432021b740e301bb40935059a0aeb24b0875ba11404f3462dd63cc2a9d316e06380a33064051b781d7513cc852d02a4829b8591c0c9e43b0218c028cc14b8591c1d7612ec052e026ea1a1522c41a1a0c6006d5071b0c9e845b9b83829c013348b9445750a40256f435c244dca93c15180a400eef03bb01df81dee077942cd0ab110b3405fe03bb01df80eb20ef7489f059a021a24f387cb2166919bc19800c6018fa099a0538222b0489438621c350e1caaee50d5a36780da006d2045b015440df8070606df011950af2889f0587881d424d4319828cc2e7d0c8085dd02ef01818181c0c0f0304039b81cde075503b701ed40bb20bb709db2a71863fa1a741ace054846538b9784af816c8587a2bf10244231fd57ea2beb11590afcc0b9a95330d3a050480b822a8743dea3ddd09248568059b833dd36128af755352199848ae8cb6065b81bf108f406900297036780a041674428a831987a3c12210944048a15f886f7c2b122bf515f98afdd57f02c1c0ac2217390b9a95cb0d3a033180b74094e025201ef51eee8676069b81521090c9fb3506c214b411be06fd42590227ce2741ac91acc8d67435aa33180cc8066603340347c0cda06920354833bc1a7c27be07bba1678473e2a9503c22b0140f3485245803047402970abe52830121a0912a37d0e85a126923e60d9e157221c500aa4739610cc891a1ddeabe517fd06ba4e0c8d768290014845ff413f813fc29fe421aa19a53832335a0d648d66466301990200a86ae4da10488463fa122857aa05ce435923599198c066406c701b300d5c0b464623018d02a32633a18fe8b7605bb8aeb9577286b246b32359d0d6a8cc60332019980cd00d8e0336834bc19de0d3e0647214f00a90abbb02442aa9914cc8946496f0f1f4453aa6c8244256110b9a8cc60253025380cd80d37022eaaa9954d61522575215844663019a4086a8bbe0d648d674663019980d540d8e066b0ac3c086a27d40f7b0adf02ff017f01dde852504af82d7856e42b7515bb81e1113fe18e30c740117054442b74435923599198c06640355036380cda06a903570ae0516ec27be42391ab687bba617131b0ab0f422882ddc0b1c8b4745c3011c8802cac6456d61ef609f83c7e34e8153330b9042a126b23519198c067a158ea1519261cac7456c0166505af0ad382b088cc6069b814043fe81cf756a305ae15a7042402b088f774663034dc0a02257311380924422a084e24fbf08ad01e3e8f475579079a8359235991ace86b54663019900ccc0668033a036380d5206c206cb033bc1a7c0501159ca86ac1eee860e05bb05849597218340a620b770d26019511eee8624113809244564a1e6a18fe8c8e559201e690c4a1aea07bba89c04922248222a1052e051f811d00a908486429d014f023f410a8552c85ae0eb1a4d684af816c0551a15334359233180d540d8e1587a183430c431fd191c85c20b1b053a191d0c7f557f0ac180b9a951d55ff0c7f435924f14198c0d8e0366083cc6474abf02444183416ee69460b9c85cd42de116384bb0a0e82e72173516ee69ae432610060c1a053113bf053834cb059d081726b0953804008200a1c311c3c8d9e036a81bf00da811d50af30530282705005581089f30d10d9e1bef070c46cf01c080e20aa2e1b3c0da7036701c301bfc8e62080286ce038292b2845b0b27837e21bf91b3c06d2036701b740db0ab020b3c056102270aa6023441130842410884a7c1005173e856e02b6908b85afaaaa907607fd041da85b20912846850c7174383860375c08028b9f4271284184e34863c398415e90dfca16d4369012c8113e42124d301f320b64aa5648c82a2210d884130c36c6f7c30cc1001084411620b3caa560800845d5230045e8d309a1a85bb045582e7433180cc4875216bc115637d10b9f42c4a2c590bd2158a0db0902f0af30bee3c67050047530d9e06d3838b91a3419941adeaa220a62716e0c1a69421afe9153318d0c260b110662035b0457553b469d0387c56120b62104945f7817e80b9a8d6f4d9c2199819eea99e08541e3342d729fe8320219311d5c95ccd30c549d1eac3b1cf9841df10f9285014b9123ab0c810422115f068e09f5048855342472822ea13b030c42bdd342c1bf22d3619ea09108b87507d0488463fa950529e486624332a33180ccc0d370359033dc0d9005ce42e6aa94c191c8b870fa284928244231fd16fc6f1a08008b9e42070259c096804b5025b01c800ee0040502040a8844e46aa410280aa3a828e01488148e0ebf43af26a9514bc6aa618feaa2743208a8801d6ca722022e0a8a1436211f314ff258c8085405700767a15f431d0058d38b9043553fd0c7f464729c880eb88a7713df21b123e70bee4e4704fd3893048845cf231fd0cc48cc74332a33180cc8066606a301ac81aee06bd0350833dc0d9005ce42e6a30b90ca40c8e45c381708092485be060f217400bc822ab0ae5040045cf215540aac15ca5074851c02a3015080a8805200290828fc0a3c290002e7217350b7405c114f6a2fb8e10416f4c2642e7d0c80a9e042ee817780c98064d073781d540edc07c214cd069d0e314a72c1ddc075a077f01de01cfe0e46077781df00ee8a99a03bca16c82b961a74077b21de93c680568059b9fec88a61d0b94e123b1c0eca076d03b90a6681d9c85b20d0b9f308200a122553508827020a01100110c04980397039d80e508c6614cd01cc10b641c3d0ae5869d00c308e674399218240ad00b370b3a253dc58b412250c80a973424c814a814ac0a5703a481eb40f5c07b907a321e655332a903528b0b9e45cfa3d7d18cc05b214bda313c387a15cb0ac2269d00c32861847b3233180f6285e002b401ae8166e0bfe4b3a217b41b3c0bbe437e0387915ee86d5036a1a728f88a18f50e288d9e036701bd80e1822b40a33045c02808a4d85272296b14a283e5c0f92a59e0e7a0e970e10275843a742e79173ea945079ba1e9518cc1c204e1e8572c2b089a741489818611f1e8cc607c72903d0bc006ba12b98748117fc86ce4368a17b41b3c06d205df21c500e340c4f3e3116650ffa073dcf20c70f42b089a740a0901865198c066c068b0351833aea4d60e309d6182aa01d9052083dda15be087614938a4c10f8207c650ed292b47ab21e853ec605b240f329294ae5a5c8948aa16c8ffa41005091284150236811b8125c075803a321d11173e85b2063308f4c340e1a0c0e150a3682d91e34948a048891511e41824522da85cf22e7d0dd09f1e46cf0313c0e181c3d0ac222ef90c308cc602f6817800d742ffa3ac2708237d085f805fb24da85cf21ac91ace86b4466301998199c067a034681a980d5406b6036601a901aec0d7f030ca186117dc05e01474a175049ac2ffa08008b9e5463212d0096a09ef0eb928d34e9021b390da28d9e036901ba00df00dbe038d026fd23e6109f0553a14d00a1889aa0c80a40f520c81ba10dd491f306cf01b480dec0718037d0427c44ae908208028b9e45cfa75840bb085ed05ef02f7c5082286154530a27d12dc0721039f03b1c0eda075a4d0b81da922a0850102ce81ba10dd48d9e036901b740db011f30467a47ec3aec19010c98064d0f9b218380c181c160f2b04014244aa1c85120846d046f039fd0ea2963703a3216c818cc05680fd9a69e02d64a2041ddc0efe03bc01df00ee88775477b216c818cc1e340fd9a7cc81bfc964046870501043b0977850f087ae07a323d993f6405b23f67287543e0816c8fc0497204d3022a20f3b04014244a1050088004410497812601cec0e464733a1ca10a02087602ce816c833c0119a08e470ee1eec0f9703e503b381ebe074e03e481cc03a528f3743d2a3e3d0a020c6605cfaa1193a4086ce4368a1b511b3c06d2036a81c500e340e1e084f9bf1913e8903d1f1ca406432d163282442a0f5170c22da0925058d4e3305e582bec928c4a34255c134f8a0c80f74076612a5a5b2940f225981d8e076503b683b780ee4256f134aa1d69342e271b46b3a199819de090e5390816c80a4a06053e6127fb45f701865185c84fc04ff02a18502a86054d4b2812078f89c6d34ac1ac91ace8cc60333033780d4c06aa035b01b3019de090e538183c7c0800a6955383815f4163c8b1f442782e192de41ac93c206a5208008b9e422e09de94f5c855402aa81558155c0baf039703a5c0f5a0f7f03e101f10080c040913e003bbd10ec27d64ae5a1ac91ace8cc60333033780d540cef02c6a2c79121c8b86126ca7e6509f89b920f7aa7ba4359235991ace8cc60332019980cda06a906778243d121c8474023901e69200aa7be0523823dc1eeea4db1e8f04fe02fe861985bb016150b08860e08930488463fa17390b9aa7a30487a243947ac84a40d84a32d80b4418d608008b9e53ca017354e362695425a012d8081027a204872573c33b41221094804884a090124919eca453463fa33d936128664065b032dc0d28145208008b9e43592359d198c0666033d01a340d6c0cef0487a24394f0484b4025aa4e1824421290128c1642173c904912a0230b918dca55a45e3831582ec412250c80a758452b0295c1cae074903b101eb40f5c07b603dc895bc4d2a8eee538da21d80a4a0d674333033bc121c847a139083d1918cc051a437b237b91b3c06d003740367c0e1a7dfa08008b9e538fa26bc0a020876139a215500aac0aae039703a5c1efe07c203e2017480ba8273643592359d198c0666066f01aa819de0d76048722ff80c3284fc138182c780f7a859d4d6126980ae587bd85cf29c710e40073d03b203b5c0edc077005d3017544e4e271b134c076986b3a19981aec0bfe030ca13f03ae423dc08f896f24d4a270107778952d34ac17390b9a8b8602e105791198c0676048728f5919ec867c433ea94bc0cc80cce03340337c1aac0d4f0364a53c85cf230584aa2983e0bb10400421224d9820021221173c84fe12b7a18610aa80556055701cb81d2e0f7f03e101f10081226d303dea572d0d648d675372033180ccc06740355033bc163c890e44a3047e83592359d0d6a8cc60333019a019bc06aa06c7033bc1a7c0b1e42c6a78ec121c8548429c24d982ce89b1d4d9c6aa20b780472168f05b20b32a14900f34a5cc423a070746b3c9ac10aa40a9f028003c7d0f08860e07bba16c83f6686fc46ff236781b4e1d0b071701e690c7c8976063301369099a3d1e14ee15220802856802d907ecd478c23c0437e212c81b3c1bcb129e8468820022e7912ce04b403aca13f826d41a151a1c8d0f466301998199c067a497f05250280821d90fcc1005173ea56f132d09a1512dc096f03ad2685c0ed485250302816c80a021fb34d2989be85cf22e7d4cb08e5703a481eb80f6c07b9077723d990a4a060502d90140410ec059d0fd9a1bf11bfc8dff4fd9036781b4e06d50367037380e180e2e06eb88428138c84e243c1a13f40c32861842f0068810bda09ae45df26f2d17ae58ce173ca5a518ff263d44fb82a7c0c32861845f7099410a021df20a000501077323bf80efa0778077b218380b3a056802d9098180ef48af7437e2367844561d0b12e607748200a1225173ea62842ac015641cbc074c03e081de12cde07be4302816c80b3a0af650b6a88ac124c04b20d3a1cc68200a12254b9026164236823781cfea19003a8a58dc0b6405680fd9a1bf11b3c222b03848455c2e6c98001dfc077d072303bd90b3a056802d90980c4c0c23c611e0212c82098222b0d3a077a9018214904b9c1dd217dc0619427e0ee78302810050912887612ef097c90880044107378399d0b3a05b202b408f1823342e7d0c80a5d2430303038181e0fa642ce816c80ad011f20a4d27ff51f3c845102e081e550b9a84fc12e6984b85cfa1901187c0c3f03ea214940b64063d4ce19fb39248889c04ae692560a4a22a210fc81e75445697320c1c18622b0884740663019d8487c12250c808b6f02dc81f58192c07d243be284c43e8005b2043b21028200212210d648d674663019980cc4067a067784d5440f43dd81f2e07ca076701d981ebe074e03e481cc01f1ea56f03bca14052cc495b50d648cc6035b03638209225404617231b9178e065002ec23158647410010c80852511158561129de1a7402e6a33181f1c867611778243d121ca3d6423a0239c36128f37440f2196808f807a54633095cc34c224db4e9021b390da28d9e036901c500e34109f064f2313863bc3879435686d5036a1d20929fa9528e5b417390b9aa530063fa958847ac8676466301ad82bc88cb64a810c7f467ba6c250ccc0cb606b7a54086c3a6ae925ec31fd0d648d674663019981b1c06c4064721940c4d431fd3468860c467f05800c6c21144c4dc88acae5c13f84a7e93c5035b235bd198c0666033b033dd1eb427f92294412431b413f822ba8f560898695e08008c7f42e1068d0191c857d032902c790c308424027e027f8457493bc24441001173c8c7f433d233d90cfa8cc60332019a00cec06b2035081b24121c85ce442782b390acc8bde02e1058746174100149f8867a467b233dd198c06640333019d81a8c06b2035081994121e890e526b017394a061d6102ba22b9d083c084f103d040045cf210200baa15cb05678168457341001173ca4c3126b0935d096804b51275293c9278c13f92524706ca5bc12210924a2ef425203318121c9c1819df05cd4d9921ac91ace8cc6033301a3419de090f4239012210924a1d704a3027d83ae4140513ec27f8f0241221128c22ba49a4931208008b9e42aa8155857342e7918fe9d6102ba21865185c84fd02f2088ac0b9ca3d642c101948374833ba445617360d4886a54333033381ace0678493506c44363219980cd00d67033ca49a823a048686df2638d0da4070e209f1aa848a51e348dcb24a582810a278dc1a1140116e04e611de245450a6c23854308099682cd017f91eac1af51afc8d7f466301998199c067a067781ad047ac173609b20430022509de8443846590d18291c09c4a2b4138d06ce50d486d18359288ad198c06622a4f0488469ba1a75198c06660331019e819de15272add22b409c5067a467ba33180ccc067603328549c487c15a42bd434591a2e8cc60332019880cf40cee48d10492453b054883330d26835ea35f9198c06660331019e819de152737d70c2f435ea91386bf436b931d08d9e03861a6184178897820021221173c8817021e810f80bb09bc808bb0c7f4320832dc435854660cc87faa3ca6894a1f2c88760efd05b03ac30cc60333019882a4e8bde209e908934e50b2f02cc816680f60a1a11ebd06050d30a1c390da40dbe48792419121d847cc87b42b7c12be1051486d066606b39a74915101e61147e1a48469ba1a710d3a8cc60332019980cc40692066b033bc08008b5f023a08f95141c84864a7901065003c19013e3c8c4e064f229f8154e8a160a33040145cfa1b751b7c8d9e036901ba00da2070e0fbd09c685cfa271909c4941d426281350845413990da286d20ddb06e84f8f236791c1c8f940f309a614386236781bbc23fa42280299cce6c1e09182e10d70f1d09ce022803079177e23f1028f07a285cfa8f940f308a670261013d51bbc8ddf46cf01b400e1806e93b570a3f023a06921121e948d0d3b235a0d39050753ec606e84d03a36780c60063211c1a3468e88848885afa36584770416837b237b91b3c06d0038a237485cf22e7d0c12060a027aa1761131e8eb20da036be1b5c86d846cf01b480e1806fe3709216d10bb8af7861f030fc31e41005203a12260dbaa3b546cf011341b5c11a2080286dd46df236780da40dae03688233d116c105a0bda2efa0c9a7cda0b3c239f088ba47cd0dba8dbe46cf01b480df806d10387239886d721b611b3c06d2036701c300dfc102e33ab04dd426e212f8097a44fa09128dae46d7a36780da006dd06ef8421824d4736c31f41a15198c705a1e5e84bc04bb913e8280022784f342e7d0c80870c038c02ef90c50327a0dba8dbe4370236780da406d5038a01c381c6c8dca0e1a071908171ce683681a1984c7041686ef2377d1b3c06d0036e836bd0404225849fc1005082c9f1710ef040045cf28d7912ce04b40d1d09b7829f04ac91a4a35882a4828b850f4455882341b51229273a24694234f4290069211a6e869d4663019980cc48bde0a4013c502e72173537dc6f92278a411a09108916048ba340838601c60205c43ea0c78863d43309ab982de1c378dd286b285cf2359d0d688666066701a901afe70b2173c8c7f42eb02eb8186c0c37030e018740c3c0645032301ce80eac0eaf03b881ee00f8a07d803ed01744174e0642064388b5145fc2300029008c6145d89f4502d821a58200212210924867a467ba8b64198c06660d8a219d80d0a0d2e069b81af40cca102b026ea13710a909a670533220790a0c084e09090b5f029022fb8aeb1527845b83678f93c8bbd198c06620d1c8100119de0d0e0487a243909ba84dc420e9abf8244219d80d64507e0800a2e243330199419de0d0e0487a243909b88470357f0488434e8359c1afc05ce430d224f8370015223e8a85520cf48cc6034281375368c137245521dfa091086624332a33180ccc06b2067b9b8584e32138937c018fa2098a1ab1138036b931d009c64271236781e2c8796426601b383efc07aa429c08ad00f40852e028e81521220e145208029105173f04884693a1a51198c06640359033d8dc2c1001108e2b3e44a8851c028f028fc0f5487a045afa2a082d9073a0e7bc12250c80a276425103198450885010e9021b390da286d446cf01b480daa06f8038a036f80e340e1e08f981269213e1a61029a031dd154e8c4e053f0c9e8280889e01f4ea27c10fc83e5943b0a274173f06050d30a3e5943568762170c11560b9b04884ed621f190d5889c022a09bd709c506e84375236780da406dd036c18648244a19010d9c86d1436a236780da406d5037c01c501b7c071a070f0126923e6109f0d30814f818ee8aa74318014d464f476b00a4a88ee0910a2460249219e919ee8cc60333019c40cec0665045f278fcf1241221447c05cd4d9921ad1128c0cce06731e24824421290094c78de0a0221c410f8088850854087607cb216c0444a858c0244288ac0b9a9be142442129110741ac91ace8cc60333019880cf4707a09108fa74d72a875d0f8c2d7c0910a1f250fa21630441821f907cb28839094808f602e6a1ac91ace8cc6033301a800d480acf15cf090e4d1c8cef8244287e41f2ca1d4421681989198e8cc60332019d81a8c06b20350817390b9a8acf0252015c90b42121a0b64059d02b407ecd3f6485b21f4e9aeb35cb048848ba04928302869851f2c870c4387238790b600d9e036901b541b5c0dbe036a07480209604894331019e80d4c06aa0821212880934a1d30d428f9f824422538128e6cca218c10020800848842c0086ac113e057d07d3a1191170c1ae542288251c0b1c9b32442390c582a8047cd0dba8dbe46cf01b480dd006d103870748034c21f7e027121ea909980796429c014512096349e1b7c86d2036881c383a406b9a22ca15220e18870e46cf01b481b5c0dbe30c9215445f7219182cf21a1829009b68200a140410ec104f438621c391c3c8d9e036901b541b5c0dbe036a047cc08d0903742f71156282506051cff06051c8d04014280011a1119e844d022d041682cf015e50df886fe46cf01b480dba06d830d30dae038a0445d154c18f208d0844e082d0450088ba15384f341225205c870c4387236780da40dae06df06c99116e126a4160122608028b9f457ba1bf10dfc8dfe46ffa36780da40da7036a81b741b9c0718036c038b81bae11f3084f8233d09c4863e4214817d04d74843d0a38040045cf284d50b62214944b3812d01dbe1f90428d0b9e463fa7c1105b41001173c8967025b0101408100759452381d7908e20a5e050721a490cc8066a067703598fcd484444260052503aca0d78292877c8fa421001173c8967025a012d80baa0524052301d791d7e8a5e0d5621a450d248cc603320349c1b0c0686034e0359809b48548429d057900c5805ce42418516852307a885230f4685cf27c1063fc2e7918fea073428f07c1108241005173e915042712261c130c440e414420b341af0b9f430a816743f668568037e237fd1b3c06d5038281c481bae0b26427122f9c30a42e790a7405c20d28271980bc068823a1815f2173e86fc46ff237fd1b3c0da7036a836dc1c1e0709038601c601c5c0dd702d00427c22a084e24e80073a463f415a1064c50492ad006b246b32359d198c06640333019e80d5806ae066b033bc167e803e09128b9f4320218540b3a1fb3437e236780dba0e0f038481c4840fe849a42d0017180b548be6032e86148aab816c43f7a7e2608008405020420a8837e21bf91b3c06d2036e81b60093491f33793141246b3a199819ac0cef021a9e21820022e793e908967025a01014174c14124359235991ace8cc60332019980d580cfe069f81ab81a1c0b3f04db217f418fe8b5f02de011c80b488b47455fa6a890b060650049fa2979017447ccdc1c12250dba0705024d21718116e165a173e8640461f030fc31ec1718593c25f840f4819840d0206a103607d21036c3d7d0034813463fc7d203f9a7eae0ec40ed7407107b803ec203885cf231fd0b5c2053429087c1008008b9e502c217f43e908967025a07bc04db410013f569fbd420281020fdf431fd407489af02d903e580ecc14124ab4070f40d648d6646b3a33180cc80666033d01ab00d5c0cd6067782cfc3b58a00f451f87d91017416c81f2c7dde18fe9f834643819043f9a1fe9100f228fd01743bf80efa7fc2173c8b5f02de011c8282486b246b3233180cc806ac035701b08167e1dac45a3a1798312c50490d648d6646b3a33180cc806660331019e80d5806ae066b033bc167e13c5020022d7c0b7804720df5a6ad5168e841a0423043583d2a1de51d9c0f76039801d380f940f970b371ff485cfa1901181c0c0f03bea3e9910ec059d28bf16372cdd0c660b3286830340e7dfa0eb40778073f83918f1a4742d22982bde0cea11fa08008966039001cf40ec8076e03b8010201d7e87664b3283198340e1a0c0d5407df80eb285200a0921ac91ace8cc60333019d019de047e023902d7c24341001173c85b1029087ef512ce04b40202810203f7c85fd04db26e241a1c91520b9b1f9928250488463fa555c0b9a85ce4e10a32dc127c104948b2054882ce9d0d837e237fd1b3c06d5036701c301bae7dfa0b6205210c5887e8c3f1286b2466301ad8a7041001080a04080fcc817392bc88cc60334819d8086a579e0d648d674663019980ce80cd60677811f8086a243a0bfa09b64342a3439198c066606b39b95863fa16c40a4205ce4f3322df88bd42e7918fe9f043ee904014fb08b9f8200a2e7d0a021150427121350134e58ee0ecc7d260a400a3f0ee90c7f45af816f008e414124e1e81ac91acc8cc6033201ab01b1c06ae059f832390b4886500c3107144e268e2e82ac015641eec87a44b3782bd918cc06fc4c668dfe86c721b21198c0666034881a40c2a4153450fc31fd191c8d8e4364233180ccc0d6f08ae904a83bca4f14a09412110a2215223e0485420290814803e547cfa0f9286050ef9040045cf27c3d096804b505d3017543d521d72173e85dd02ef039bcf8642e7d189e6f8e08028b9f44b7025bc0ec09a3f09c305b004339f15835205748244a1b741b8e04ac09350489436e81bd80934853e146f06e846eb236781b4e071807170427c63bc1b391b3c1b5a282484004f85a1020f0841439347a18f628248b5f3e17054e143f075538c506b2435a23318199c06620673053c8f0b430dc0c3a76b208008b9e4f372259812ce04b4025a812d80e7a0762076f81dc008100ba602ea87bb510cc04da4687219981ace504a0eb29eac05af862c43d460488430ca186117dc1eda02e721278127c0b7e02df0579137668cc6068b04ed863fa1ac91acc8d67435aa7841198c06640333019a008540d8606c70345c0d240cef06bb01b101a7c0c8e4e2d02ff90a640650075b21521141e063544ff81d790c5c8a2605238130814ce051002432271911be06e84374a36780da00de6037a01410e09431fd0c820b5f3d4909ef4346a33180d7406bd3ce91ea1443387840f344122118fe9e850f47017390b9a849e065b817080a908d37434f23318199c0cde03468339813de045908bb0d66435a21990199c0cfe068b81af01afe1c5a3ce7048842a0824f8093805ce4c2986ad50d648d674663019980ce80d2706bb011f90a288c5705ff0619830c23079111c05be2a691aca09cd1e6c282519bf080106b24f32233180cc453ca0b6008673ca505b108249c218200212210d648d67435a233180ccc0cce0331033bc19cc08be4f1221110126e081e421204848f0e012210b9c95e7424f033bd117c86660ce50488463fa243d2bce849d024e01660ec441480d91c39f92cca69ca0a3c0a3f1e5f040044872243d08486fb218fe85c206472329830c47891121c948d0ce516653551095f0ed4a17f81f2c0e5f03dd01d980e9a115d435b21ae1198c0668033b0333cf11c2cd822f414803c3a847205af890f824421728af2c52a0e93c1ac90d688cc606670198819cc0488422f222f9386c849e35691c4f3571048843592359d0d688cc60333033380ce80cef0673022f9126e6ac60800848845cf2770112ce04b4025a81d84080a04080ee921ac91acc8d67435a233180cc806660667019d00cf40d270350036181b1c06cc03368345c19de06a4067301179117c9de04245011c8d58c122118fe84924d5281298094a0454031682b3c15cc855c044ba71240cb8323a09108c7f42e6a50482b0895cb0663019c408bc84a60249233d936128664065b8337c0d1c09ef08b30488463fa7529091c06440d5c21ad91adc86b84663019900cd00671035901ac0199e05cd4d3a0171135e4675e0b7869fe177c84d4137f1da443b881ee00fb41d520efd1d9f471f81ca81cdc1d520e451d9a44b301d880edc1d520eb31d8703e503b3834361de60d6c8d6f435c233180ccc0668033b033dc199e6fae09108c7f481f2127409381d4c172f059a05fb017e00b601d500ebc21cf01d1e0754073f271610a380a3f0e90273a0743c75813ad28526076303d5c0f6a1ab84e90214940d6c9ce8066301e611a6e0a3f3491040045cf275850aaa055605732351938321a923abc6ae20eec1d29435b235bd396c8cc6033301ac819ee06c802e72122118fe941229c71d204292966587bf01f21208c915835710548465b85c4824425819357086b646b7235bd0d7094090663019900ccc0668033881ac81aee06bd0358033dc199e08be4cde074c9094c0b5e0b9b0488463fa1249093c088e02e6217110c308641183d077947779ab885fb817e40bfc0f96072f81d980e9a6f0e355c10060b341d151f2f0a1e42872237c0974090f426ea19e1199c343e0c7a871446cf01b38d54424392bce04a409250b3702b40af782b0955885cfa1c300e30109f0e71a38b91b4e0dfe02be22bdd0ac0671209128b9f4318813540bea04d402d5216b10954120608028b9f4e7687395213e8661038c2647c1b3c06e83993040145cfa1c51399e38ba17ae2efa0da2913639b5109f39c50c7e4df1073485cfc19010c7c8c7e462f8313864f418f918be06312ca30b9f436721b511b3c06d5038a03878385231fa0c7c8c7e43189af386cf0369c0e180dd6399310290de60af784e32441427141158c4e4100509128b9f42ac015641cbc074c07bb21ef10ef08af6428081678207286fc444f9124835b235bd198c06660359033dcc2bc1221173c8c7f42e6a1ac91acc86b4466301990199c067a035601b300cda0cfe068b834fc0d5c06c206bf82cfc38fe1c8e0e32817610c30860d06472189438cc853c0249216f0361670ee08008b9e463fa15040a620530064727198344085e002f082f180bc409de483085a58359233180d100d8e03660712027241221173c8c7f4297071940bb0861843068323938cc8542029e014e80924850302de011d8141c89d7127f1615173d0b9e42f002f1827746eb47cf41001173c8967025a81014832441303b4c183432a414c0088c13b60800848845cf21030081a046a046b01761090c97b00d6d18ae09430d9e06d381b381bac50760c1a57d6173c9c4518ff11f3204b0618430681780191c85d8453b9615835b23318cebc1af52b0e35fe08008b4e449fa107055fc614c30cc100109108444049b82079084812160c8086f6038c044fc28d415d10bc8186a37ae271a189c0c4f35dd0a3f029001d111cfe8a6703029c1188259b9588ab0412cac2433bcdf5c199819de243e0cec8cef4663019981ace561218fe8d8e0b53a29dc64741308286c2e7d0a3c0a3f029001d190e888e7f4261014351bce86f4437aa36780da006d2037601c300e3006e9037c81c540de0109f08a8226fd09a80bbe42730313c13cc8c7742311bef85df2313c63bc28bc553c31fd0c826e8a106c207a091094a829710472092505ce42e6a2ddc0b78104b2a330bbe4627191f8d84849285eb9a2b835ea35fd30a68cc6066702ddc0b7806b42ad904c5026a0bbe8200212210d7a86c04663019a00cc4067a281506b20b9b05f5177d056a045b1032845b88cf835b23318338c1249194e094e0a910b9e43dd040f92a3c17620c8086ce4368a36780da40dde037681c6809cc0c9e430884f4853f8c9e863fa3239183c8d8e46630d77859b857985cfa19010c0c0c0e0607818200bb206482c391b19191d0664035e0c1e8244231fd0ca40ca7030d235fd31628cce034f01ad0362a1522363e122235ce10021b1c0488463fa17390b9a9b89064725791129c06510d8f24550637431fd196c061948b386368a08849288170af782ce0114046741a1426e41001173c8c7f432906dd912ce0edf026ea323936321a1618fe9b67026e21a151a1c8cc60333019e81b1c0d670647216f00910904244a71acb8d8c22e790bca0400424426cd8368c049242df01274369a0c1e44bb86d55109c1a56424225ec034cc1001103c86624663a33180cc80676033a9b2886bba1af1198c0664033a01a6419dc6cc20800867a467b233dd198c06640333019d80cea069a033286958103c841d36510b9e48bd8c7f824422538128e0b5f048726acc2e6c122109249a56024e9b2886cf01b400e3006f9215704844289047e8467a2bdd229647ce08008488423502358242425382e2431fd0d3a0d7e02a42329830d433186c7468e826ec25d80a5c283e129c17360d0a0d3706bb81af409ba8548430d2275860f414e428ac2d1908ea2afe0cf48cf64663019900d6406b002e205cd8200212210cc40d270350014550948047d02e6a2079159e0d6742ae819980d482b9a189e2efa080088be422f22298a06c69a85df4133840f4109440f429d83cb42dd80ab81a820b9d042e34651a6131c7095f0d6486b3435ba104a4663019e82824410a0d648d66435a21ad5198c06640667019a00cf406bc06bf834f82084861a42a4214c060f42e1822ac0b5f0b9b0d9e0dd91a860d6286a900cf46af2170c1aa4034001a800d541a6f0f2d084e103d066419dd04e609e91a802085095f35450cc60cf51a60205d19aa173d0b7602ae0b4782432173922a433be086a243e090a890f428f047e821c010d820b414700a48075e42388a0e8200a10e410dc105a0a3c6a7a198c06b234e91a5034e90c7f435503638c42c100109108b9e425a012d80ec20ed60249214e411ee289e198c40160cf48cf6467ba33180cc80666034881a500cca1a76040f22398097a14260b600b760d3a215701acc9a7a168d05be05af811c8282485a446b321990357469d840f4673037e41b7424d4267c08f8145a16ec4ef211ee14560802843a04378416853b01158346e0ace0b21188418ff06404717838d8ce1425dc097a299a0a3a052e0a911a400cb90a660a911027173f0640438621c391b3c06d2038a01c68213e1a54193d06ce082d099f0267053d862f863c86ffa1b546ebc17390d688cce06bf861888359049820022e790aaa0aae0b090488463fa2938149e15220c480a5f0a110a5f141d063222690a270c5b0c66340f1a3c0dd30715436806f48316865c8687219981afc1866080084550c5c059082e6a1708bcac10c840f4549c26ec2e7d0dd09a0746cf018c4b1b417d05df42e7d0dba8dbe4370236780da406d5038a01c381c6c678a173c85d845ff21ad9198c1aea0a4a59ba0a4a59e21bdc28de0a7013ea10ec3b3a1b3c0e0f038498bf8200a681c220209c64271226180852105a0e18991f46cf019840e2818fa0dd098cd1bad0400424422e790d648d66435a258c9198c06640667017080cc4067a035501ad81b1c06cc067f033981afe061842f00584d0bb096274453011502bde05ee02c082079092488be432e21060b0a42ef9213e635e173e8dae436c236780da4070c038c01c588a2c1600cddc1ac83396173a08028b9f4814815f115ee8bbe42b0815b020b4130827ac3678384c2e7918fe8d77035e818610bc065ae0c622efa15ac2efa2c8037fa193c909f062f063e858fa1635084c2b3a2c44581a09128b9e43202664c32d4852a029603c79325a19a808ae83bb931d004500233216781ebe8bf602fc05d885cf231fd0d6c8cc60359035dc0d7a0618430481780183c865202e72114009e88ddf4368036bc08cc859e02d80f5f8244a190116dc05b903ca264b432fa077c42ff045750f9286b6466301af40c3086090228065f10b3c0daf458b21b40381c63a0173c8c7f4228011990b3c07c945fb017e00b6005d8435b233180d640d77035e817390c308652183d19180c83263a432ba0ee748aea1ad91ade8cc6033301ac819ee11772b9704884c968650d198c067a034401a340d4006a603550271c0afa18c8422b012490b780b5f0a99a614c1acc86184332018240d78193b464f98c385cf235dc0d7a0618430481780183c8c9f0228063610b3c0dae46d7a36780da006ec03800377c0e060e17027302bfca0842e79150e1177433d233d90cf88cc60332033380d7a068e034505d55138e43de0c80870c4387236780da40714038d18ec85cf22fd80bf005d8435b235bd198c06660359035dc0d7a0cf708bb831fd0c308c1e4329016c02e7431fd0c8098e903bca45750bf20bf7035b233180d640d77035e818612eaa0c1e464f819480b9c85ae0c6c236b90db08d9e036901c600e2c109f064f2317c31f463610db098d64b7b21b4809aa5122173e86dd46df2618d1b3c06d2037401c38138c84e244c39050822816348318863e85cfa36b90db08d9e036901c300dd418ba177d15f4191d0d9e06d381c601c5c43ee167e169a080098be173d05cd42e102e18c58c2e790c32861842f00c1e82d00b56827c22c790be20428159d0987138d04fc0f23084f129f06f646f7236780da006f8038c90ab835ea614d198c57920da01b8a0b5c189b4547845dd0cf48cf6467ba19f1198c06640333033380d7a0d5606b78353c0afa15f30c331897311b104906372151830cc625416ee173a0d6486b44663033381afe0791427e0582830cc31fd310686b2466301a980d540d8e02be82c7d0b84323a18fe85ce42e6a1708170c0c8e4364a19a00cfa05bc207d0a7709f30488463fa2ddc0b780c8e4b0584928244a1140113c07ce03d8849a83e903d980f988f8f48f9911782cf046887c721f241ebe11f320990401436ea36f91b3c06d2037401b44b1e41eb41efe07bd48260f7786c70c8e88bb85cd860b183f8417844982818a0e835ea35fd198c0cce033d01ad022ee173a0b7c546609f806b24b192331814ee068803468271c27cc2a9823e68c774b1a86dd85fb061a85cf217080cb885f00b21040145cfa5c742d1616c8420b216b80d9c8d9f4368a36991b3c06d003690369c0dd00dde037c038380e200e26038a037bc0e0c070a06df01c040e34070804e321389211e84c204c38133017ce04d402f6817d00bea17d70c0522cbc0b3204664467a11400f6247ce091297f70c0205f190f5a18010f7b048943dc03e9d213e11f3023221140113c04f2057f01269154e8957165d0b9e463fa16302fbe8c37030e018740c3c07b803cb21ea90f4091f3029c0147408c8851442280349d1f3e8cc6035682dd808e816920c2a0b8f0be321eb423e604644467a1140be3c12250c2a0b8f03b10427c23e604644467a1140113c04f2057f01269154e89570597016c859f419012f7e8450023222a9823e696b618ef0489432022bf82e7017a746478192814dc066108f982a9d0a8085a004ab812a42d6c331833b410010910887f0398a2dd812be16940b9d0676090d0615030905e412f248526039503a3c1e3c8f4643d8a13f00a70095f0bcb217082d4e91090b9b163202e6a1739170c58ae213e062918ef0489432025d302f14872a0ba40e668244a19012e5a1775432d032790a54052c078f23d990f6284f4427e029dc2dde859442ce8221c0b820f5f44af96b585cf231fd2e8417550bae017612ec096ef42ca216740b8205cd4359233181b1c0c8e430501861185c84fc05fb0791879321f3109f80c160c310c7f435b235bd198c0666035901b20b9cc2e79151e1177430c2186519ee85e00333035bc2ec412250c808e8f03a82327923e616ef423222e38113c126a18fe86bd46bfa3318199c067a06c701ad022ee1722191d0488463fa2d9c0b6805b603da01f35172c91f30b4a2221c2324122118fe852605270293c0a520e8e03d9247cc0b28859d21ed05cd42e7217040b7a16eb0f9904014244a190116de05b80327012502e0a86e84374a36780da006ce03760377c082c844d04c3011910a9c04e613cd04864487a211840f41005173e89c642712423d130c04d402fa817d0082c8d9f436801b700e1404810b5b040146d721b611b3c06d2036701ba8b1e42e7d2dbe16eb45f384e28200a2e7d2db496df04e321389130c05f5020b22cb91b3e86d00e0d06150374a5b550da007110c250b9f484782ef9138c90600e190401437421ba50dd48d9e036801b480d9c0ddf036c01059089a09862c73040145cfa19012d1604164367236780dd00e26038a0271909c4908f42610261c0be81101431ea1928314c2e792d32969e0b53a33182d488c1602ec235b91ade8664033301a380d125a960d10068d04e389ef835401ac80d7a058642e6a15c430d415f90b0206a6466301af430c417312d2886b242bf2331835342e790d648d664663019900d6c06a902ec23058587412250c80844d04c3027190dd296804368014a80a580ddf13cd0401437421ba91b3c06d2036701b740db058fe0da286d4436901b54b2f4383c0e1205a00b550b0e48ad8d66843b0f768200a10d810ec043807af81f241f2e0730020b21b390da286d446cf01b480daa0714038d03878b2c441250b6206b6488485ce85cfa19012202909f03188317c18fc8bbe43130c9e85cfa19010e12070c038c02d5d177c909f062f8261c193c89c643130375918fc8da71c5d041648f981134232445f020b41059098c2efa09ea854e08c908760e9d070c177d0d9e0e2911f308c90aa618fd0c7f435921ad1198c0cce06c7035fcafbc122118fe85bd02df152b85cf21aa80d6c15f20b1b06d01bbf04004453057bc103c885f117d0652191d07ca42cf15df835921ad1198c0cce06bf960a82f7065c82a0893f85cf231fd0bc0060c02ec2323917bc05c20b21053c09f306a6035501ad80afa57ce08008b9e42fc02fd80bb086b6435c233180cd0067106678117508bc882f042b881e830c21830647414c4277414f032e457ac5cf42f782ec41828188e195208008488445301150a0b42c790c308bde02f005d8824421739093a243e09108c7f433d0363824fa124a28281526444385755153e095f08f903e99290a572e2096198a12be158242a8855fd2b6415ca2b9d0cc62b0911f3495e83e9916be54ce080086b246b3a4f14198c066603bea198819de060508f9a12c40dba914746cf010840dd0081e42712269c0f528b5f047381478487c10010910958c4359235991ace93c50663019900ccc077d4331019e80d1a0cfe06778181423e684b1036ea451d1b3c042103740207909c4841802660269c0f2a87a945af854d80a70051e024321249128c13ea16be153308f90fa68338a3399198c0cce035a02d7c282455fa2ace15680abe811403c5455b42e741221113e155b0ab5a1df5278a052008aea50480d6c8d6f4663019980cec0cf70a54049285bb854642e6c50940efa889f2ab70b5f29df0450044f81e292ab6077d4a93a1989199e8cc6033401af40d704efe0a0211f20aa88fa6856b8416835921ad1198c0cce035b035fca70410050910848945af854cd0d648d66435a233180cc80cce033d033f81afe061945f7054d8092484a2024d2451d0dba8d9e06d701ba0119e842909c505bc0298011c849fc122118fe941202e72173516ee0b8602e101249191c867d433406c98885840082002257c29a894e20a8a22d7c29de050129b310061adf067d42e1019a00d92323a09108c7f433d036382816124a0800848845c782d7c29de14f64359233180cf414fb0234236bd23a886d0021081c0c1c2e081e458b210c00b7405c043bea24d828f6124a28a411f3458b21b751b3c1c0a277c94d84381241488f9c100110bc0856103d0488463fa19890cca8cc6033301ac819ee06c80a09017390b9a940c09250a9f02a814df882486198200253610d648cc603310149422161df6277c87034368036bc234410050910848945c7851000b148b1642b0816e8296c13be4359233180cf40492449b017011c2c8e1746cf01b400d9c06dd06d78105909349452022d04658249211c8487c52300f14949809df21ac91ace8cc603330198819de050009e281df52944040045af8243d121c88e7047b081e8302828fc1e7e84c204f3a27191bbe86d00dd30af74a2e0594828e052500efa93c5277d052203d4a4ef916be08f706b3a24390ccc33be28a41483454f847c81f4c8b8602e624f140a4a1df628b6147b03bea4f140b9c85ae0a31a2fb89ea4140423e4046847d321b61170c06d202e621ba80d6486b44663033380d1a0d7f030ca2fb8289804e243d4a13300a720795422b04fa82e621704170c0fa642b402c9915ee914c0e0b144745f70514828ac05200efb05010234251300a3c1ea6171e04b208f9a17010dba8d9e1c2d06d848ea21b48134e06ea09c5052003bea140423e40fa645c3045582e641c090e068d9e036801b741b5e11f30234214000a02078a43bea4f142858942e466301ad822ba508a0cec0520284304884a12a45751ade8666067b85048249418650d7a8cc6029013d3824422d7c121c84a40b9b040144e321389098809a7082d05484288850382492111040f410a89fd416f049fc2d7c0b78173a171e0b1648a885c08222881e85bb82e1c6474339c9ff41001091086b646b7a1ae1198c06660334019c419ee0ccf022f222f9088a044622b504014244231fd10ec086e021c81df5082c895f029001b391b3c06e506ef01c082776078a49e284ef9228e84a209ea245750d6c8d6f4663019981a6e06bd067b81b200924853002a421e5514ee061843068c8e882581001173c8662035b018651afc866606870137509b88977025e0207909a217620d6486b44663033380d6c0d7f08ae8619858b216e816be173a08a0050004f3a13d114ce265a080284894597816600b32059a07d323e790f9492bd08f984e700f1484500280047c910dc043908ea01059119c86ce445b8367809348dde22a309ce09c3a10a810ec077d44af81480271e922548aea1ad9198c06762713124a44bb813751a1e8cce033c02d7c11ce243e08008b9e48f921534153e050103caa1df526d685450547045dd0cf48cf74663019980d0a0d1606b784574255e897704db21375133c082f02ec2305c2784100525d611d4029004cc0253e882e04bb810590d9c8d9f46cf01b400dca0de7038101c18099413530232a16550b8c451e09248470121f04894230022dc0b148b16424d22adc126c04a009a4010c026ec1221173c8685434323439198c06640333019e80d1a06b6035c81a74092491fb453b026780a9085d842970305c179e8f3f43110a1f8200a1221091286160912a45751f8c87e24417025dc0d6c8d6e46b7a3ffc082c8cc60332019981ffc06ce468b034dc0d1c0cf706a701ff41b3c057e07fb81b941f7e87fa026501fe00fba8fef07f701fd80fea07f407f383f980fe207ee07eb81fa80fd012f10232a1144116e11fb424d21360126c0fb6424923f1d14ec07e602a4213e509d23ede0910888708a3a13c109440530092504894210822d80ad405944382a36781b5c06fc0232a227c093484a2029004b4917dc122548aea2bdd0d6c85ae0663019d811ce0430121f0488493e225dc086004dd4342a34391a1e8cc60333033380ce8067a034e819e0092485300238015210908853808fd0401436ea1b791b7c8d9e036801b480e040706036884730082c88b602b505948200212b812bc0a870547045dd201c867a467b21338198c0664034281a3809b8842209f504004244a148024bc927c08ea04a1908a208b7024d224d80858081e480721989198e8a760663019901a6e06bd034701521185e84ea09f304014232a1138228e841646cfa1b400e0c05c60b2b0b7e191d040042442122518fe8421045b015a8103c85944331219950e0a8cc60333036781a6e06bd067b81b201b5c0465444f812690944049242980152114ee0c8e43068c2f8200210052496081e42108133823a804dc4342a33180cf4068d092701059089c11fb08cb0d9f436801c18913c48dc5cf41005085408760437010e40efa841642900367d0da286d0036901c181b7c0795420022e79245a081e43312333d198c0668034281ae009ba84dc425e026782ec4133809b886854663019e80d1a056808fd859482002100517dc061607e321f891ffe0ffe03fe83fdc0ff407f807f783fb8239411f2443b021b80872077d420b245751b3e86d146b7235bd0d7086d00369019900ccc06680383036f80d1c0cf70667820790ad0059443caa1338091084894228822dc09f4849a453b024d824944798244c122523c888b602b5016510e0a870646cf01b401b5c06de0812a12c40964126a0802848948ea04095096204b208a3812690dba8dbe46cf01b480e0406d102c52158420b410051b5c8daf46cf01b400d9c0703020b21584089c162a08008401428081e550efa915d435b235bd0d708cc60333019a00d0a0d37067b83538199e117702bf020791f7e8421026701fd80fea07f407f383f9823480416421c81584089c058a4381a1b400dfa05b20af906ce46cfa36780da0070206e781c1809ac07de43f801fb41fae07ea03f404645118c046102c5215d82ca410b00a400fb6426d23f1d0fca87e607e723f3c0fd28fd643f623f790fe40fbe44e7813a00a908fb7427b011803ee426184e341761191c8d6f433306c88244212b812bc124a209619ea0ccc343a0a5c097602a4234dd0d3a8cc6033301ad81a1c115d136d0c6e48aa0d7e827e079586630d3788358d3785c304928663019900d100d17027204ed85cf217e4891c1990354c124908a4207a22121ada0b822d5a21901ad20a6812860ccc1b12199c1ad20ccc359e0a6c13d20a02271a198c068d09f5057c46cf06fc884e902e836a21b541c3c40ba0802901f09130bbe43202427c18fc863e4313018c064f41001173c84d004cf81761103c86b843340ccf836901c6884fc2e7d0da8912f036a838785df419010d9c86d14880a36780da40630038a01c68193c862618fd105209350bf70bb10489432022e3c0940049a423ca17010a7c0535032a8aa7859f8b4782cf011402344100112be0548469ba1a75198c066603310343809b8842c0218081e866306b282d9063e882b8d378332068e826281310177c84d5082d06ce4368a36780da40714038d0427c31f4427c63f410590898126a17be27be173c8f5e42cd0257c0b60105103c7243810bf00bf602ec21ad91adc8cc60332034dc0d08068e02a42147813de9067134d10c902a4243680f0490c4426610568867841a82096040045cf21ad8210685d84839220f8083813b6182e061a482fa1af509800cc62107069e4667035fc30cc10b40862207a0912851e051f81e890f3084c20533826f90dd086e94375236780da006d2036e81bb00e300ddf037d01398213e09e64553a22780a7c126a213e2a9e173c8d37434e233180cc806b603368345c0bb0844a060b89df83202198484e440683874198064f41310098a422e09128dae46d7a36780da006dd06ef812690a6c279a16ec173a08028b9f44c30261c082c8bbe436a21b5470f43678386414d827ac100822541b6023441001173c8662035b0207920e605d8460b8186920be8d7e45e7019980d480572442385748269105685cf241590be2061942b9235f90ccc1a92198c1ada1a2e8664035f06198200227bd084a13e609da84ee4307044a841b044a86cf06e88277218691a2e86640d7d049a4273236fd1b4e1bba198c349e0c3289ef435ea3318346c367836ec13f03c7413545df42e7d0c080601177d059c204b0cc6035e861985cf22fbc0bf4176209108c7f45b3816d02e64122118fe864503230492824421f201ebc124a173e85e8099504684818057c8244a11a1119e889f022d049a8467a2bdd0db086d20dfd0b9f430102ffc5df416640c1c186a0b3c05600af9060303000bbe8200a1225119e8468445b022dc089c089f020b212690da286d21b7d0b9f46d721b611b3c06d2038601ba8138c89be42f9018105df41001091087b503e101f54103c84924332a199867bc100109108662033d020791efc124a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15227 19322 == neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15227 19322 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 17 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 1 0 (by decide))⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scCapC 17 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 110, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124
