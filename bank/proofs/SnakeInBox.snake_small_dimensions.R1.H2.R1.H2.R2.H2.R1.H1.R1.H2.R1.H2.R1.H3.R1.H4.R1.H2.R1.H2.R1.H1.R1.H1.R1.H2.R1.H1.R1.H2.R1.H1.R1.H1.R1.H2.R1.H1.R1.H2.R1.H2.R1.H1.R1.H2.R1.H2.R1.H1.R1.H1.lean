import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135801968418983) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 17248559289) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 131405666967695)) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821)))) (.fork (.fork (leaf 64327403610181) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804116164807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 68727329300565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805189939383)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 141303956283625) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816731)) (.fork (leaf 17114816699) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201489432) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 13691150412) (leaf 942171)))) (.fork (.fork (leaf 1794163) (leaf 37716295688)) (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38656098346))))) (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39730249820)))) (.fork (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5128809) (leaf 42149421623)) (.fork (leaf 5210739) (.fork (leaf 42954826297) (leaf 5292669)))) (.fork (.fork (leaf 5325441) (leaf 5374599)) (.fork (leaf 5407371) (.fork (leaf 5456529) (leaf 5489301))))) (.fork (.fork (.fork (leaf 45505274433) (leaf 5571231)) (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 5702213)))) (.fork (.fork (leaf 5718705) (.fork (leaf 47116083781) (leaf 47518786119))) (.fork (leaf 5800635) (.fork (leaf 47921488455) (leaf 5882565)))))) (.fork (.fork (.fork (.fork (leaf 48324190793) (leaf 5931723)) (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 5939787)))) (.fork (.fork (leaf 6062811) (leaf 6079197)) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6308601)) (.fork (leaf 51814277715) (.fork (leaf 6341373) (leaf 52485448277)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6349397) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ee984288f6c42d5d26e9860085d2449d208349974c30042e92083504618f9a449d3094506a2831bc2d5e16390f1c8acc446021f7906238291c10f60a7b0fdd85c1c3e8e17410428830c413a20b851b984f9a651120c6f0600820d42f7a1fbd052989f24595208fd0afe8efc42be60adb05ed85f0c3d062aa90b8782d943eca1def0fb7824e42cb21713118087de46d022961052385d0419c60a7b06068348c17ce0a829554c20d46fe232491f0887de259530c01041a87ef45c52170f1bf887974649221490fbc877bc16720b4304b287dbc14b22d298ba08d4a63f76167b043d879ec3c2e0c971f14cddc417a52e298600820d43f7a0b650fb2877bc3ede0939069c827f42dce1de7043d82dec188e0d7b0fbc829642e8127c9841a85ef478921dfd05fe87ff45192170f0ff4832d419d60aeb0af982fcc2d560cab0435832143bf215c506a885abc3ede1fad0fcc88c04126128c984008dfc464921f790ef78d5242be61f0b0b55829ac46930c850652832843ea13549845587eac3bf215c511c885aba42930c010fde8f82413fa1fa11d24c5b9c54933f9104a44c92612720d391f044f126106a3bf10af9822ac19d60adb065a87fa42e1e2e89113085d6c17e6088b0f55859ac190a0d510fd6824c42bf62301043d822642dce2fd09744c5ef42f8616830f418260c7c120a85049c826ac3bde1ff30f3582a92511308350bde828e42c721e390ef78f8242e1e1fe905b2832d419d615f3053582d6c12760aa511308260c77613e09860087ef46fe21e5d0fbc89b4413fa1e59044185d043f76167b043d879ec3c2e0c971ff8cddc42fa52ff18428828126fe31e5d101849fc63f3a20309df8c5ef42d560b5b0fbe87a0c1b060a849af8c57cc17e60a5b042d834f43b7921f185b085b843d012ef19bb885ed26de317bd067582bac2be60bf305ad82c2c19561f7d06c887c8c2ff128f1841d8c3c6196a20f1840587baa7ee30aa904e88f1426ee308330f7985bcc2d652b718ba487ef4188e17470fbc87814140a09030b2a827f442e30aa91f38ccc0413cd2e7194d88216a6ce31fbd04fe8d8c464e12a71843d857ea64e317490fde827f456621ee704f385b4414f61e7b061887b1c110e0a51040289142776316d9051c877bc15260aa49ed8c344418a229311688496c64ca217f89cd8c2fcc195529b185f985d6a63630c31069883544190a16ab0f55857cc17e60bdb0bad82b8c65c216e29a58c79ec13cd24b18ba4857ec3bf6087b053d85c1c3e8e373185548595414093b318f9e877a256630c010fde8216418b22d318ba08d4c613fa0d7b05bd8779a5263171f0bed82a8c17e60cab0bfc4d8c62bf62631843d85b9a74631dd106184a8c614020d909918c2fec1a6122318fbe8f0c62be60b5a9618c2fcc10d5343184f9857cc2c1538318afc877e415460d909018cee4441a13fd18f60836425fa30801041a87ef4128a0c85054287d442ec60ca10efc85abc18b21f9904fe87dbc1a7221510ef74db46690226d1860085d242dce09e70ef3821ec3cf60b7b0afd8581c110e0d7b12a8483461802174906238591c3c8e087b0f3d825ec3f76170705fd8341c4aa3174104a4835243f82325090a8c259419493e51843d8311a5ca31df90b718994619560bf30bed4a94610060b529928c35c46d4122518521827f278a317490b8385b1c48a30aa90eea8211250a30d0904a44c1461a9216e71fc8c21ec2c0d2f91843d85b1a6f231ed113c8c7eb412613b9186238f10410f6170691c8c7e643edd3d918600820d43f7a094506a2831bc2d5e3fa11a4885d041af60b7b0ef38ef843ef21779062c878e413f934918ba4858e42da2177906188ef8414a216e704f3821ec3cf61607044388c4612923d11850482aa25a2308350428831442d5e171f06a28cd0242231fad1e604f8463bde09650b2c87dba4c230c010afd82fec4602087b0f3d87eec2dce09070b238ef8412920d490bbc828843f42174093f0c2ce413f93be18fde8788c184609fc91f0c20042f7a1f8d0bc68c3842f061e81047a87df243c308350bde87df417060d530b29823942c2532e18bde85eb43ba2171f063785c8c10c61f7c9470c5eb4490130e18bde827cc181615f305058206c17b60cdb0bc682b8c2dc61783060187df24ac33e6105714e58617b60ae294b0c5ab43d5a24810b8f4f9862f7a1f8d0bc687dd42f061f7c9530c58e42ef13261843d87eea44c317bd066187b0c3ef934618ba48214412420c3106b88274415513fa1860085d24188e16470f23821ec3cf6097b0fdd85c1c17f60d071e20825241a92174106b8821446d430aa90f74830c275430b490fe98357416ba15bc9e50c25241a921e091250c5dc4155138a1841a85ef43efa1f83043c831e42eca17989390c2d243fa60d33059987f2246431fbd0581823625a430c011d1083524120e0d070f3d825ec17f61ea706988308416993a21860087f042c42222186988c70416992c218ba4834c412621651056882aa260430c0116e082524120e0d070f3d825ec17f61ea7049885e841a992dc186008368410c239c184988353463830bfb10e0c79ec2d4d3ec18fde8288c3f8609fc9360c30042bf6160704988368412913cc18fdd859ec10f61e7b0afd8581c110e20c184a4835242e920d310498831a43dd20aa899a0c7ab4154616e29ea0c21b417ea0b4c9aa0c26b417860b8c9ca0c30043f7a3381043d87eec2e0e16e70ba08f1043ef232418b118208c13f93c41860085d242c8e1e470f3d825ec17f60d0704a4835241b420a090618831a41551338186008581c188e09490fbc825e410461fa11b4085d02430309790683825ec3c8d36818fde87eec1af6087b05bd8311c3bce1f791a40c588c13f92481860085d2412620d310f68857445e030c510b2889c062e820aa90b3d8cc063cf608869180c7ef42bf60bfb043d879ec2dce16470fbc825e42c861e2304fe4d80618021749050885844186132018ff987d2a44030b490b5785ebc3f913401840082d2413e60b4b0f408367c3f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3175852d8256c7ceb15f3040582d6c1176083b1a2a4a9d616e20d48993ac7ba4129122758fc487da43b792c7584918d1d63bea0c5d05a64e1d618021f790bbc829641272174097dac5dc41a9137b58678859224f6b17bd0f2d8256c3fe6080b0495820ec5d6935b58bde85a2c13161ff30505824ac18762eb5863c829e42dc60ae30fc18280c3ef922b5844e8277417792cb58f6e8d2d6127a1732925ac262c466938b5840082d2416b61f5b066d857cc3fe60a0b054587d2c181623358fe8820c42e220891168a494d6100217bd04f982d6c117634550fed87fcc12560a79063c82a642d321e81161ac5f643ef93435852d8256c2be6080b05ad822ec10762fd5904a8d1526fab089d05de49f563da23bd58586822b257ab0bdd0b994cf5616921749041a835442ba209850554823542d521fc890eac300479822d210ba04db5610b21f78936ac5b8c15c61f2306518d35245ab15f305ad822ec68a934d58bde87f4c10c60c63186ac7df441ab17330fad87fcc157537558b82833e24eab0b49041a82fa42fd21fc891aac2d2c3e960ccb0af987fcc14160bdb0fad87aec68a93e5585a4820d45ca21ff9067c82d5411aa1f450fe487aa4138934558bde87f4c2dc60ae30f918328c7f2b1f7d0fd185cca6f2b0ae9069e49e562dc60a7915cac7f6c3fe6092a91cac57cc2c560a7896cac26846a813595841a85a5419320cb518cac33ac2dd615f30ff982d6c125620950fdc4aa56622a1fda994ac2434129922958af9833aa792b3c3106754b2562f2217d09a4ac57cc17e60b2b06558c25619f215f8904ac5ef42d862cc4978ac2fcc16353715852d8596c2be60bf30b0d82c6c2e9a0bcc968ac7f2416a21e80928ac956416b53915840682d32522b0c5504b44c4563fe6173a908ac79a42bd93e159cd887fe25c2b1fed05f64d856101a0920930ac20ec1016095a950ac5cec642b1ff30f2d488563f721f21053c4b0562caa09049a0ac57cc2d5609849c0ac2d34502b087b06534c0566fca20158b03821ec2dce3ec09bf2c30041a9235e50ba087dc42ede300516f2cf9c47d8135e586bd8979616f61de71f604a796169208350fe987854122a0d15058a8575c17ae0d770bbb8353c2e9e1e1f048f82a7c2b9209331a628d49411862aa50b1782d1460ca0c0112b28352411e221110ba04959618021fbd0b038781c10f60a7b0fdd85b9c3ef6174104fe8bba416060d031c328248268cb0c01178085d2270cb0c010fdd8891260cb1ed11fd24819674923ec09fd2c8e94189a0d0913d2c252414c21607043d833ea474b0c010fde89b041262087b05fd85b9c3cf609fd048385a9c1a060949043085932554b0c010ba48984477c216e704f389b4410f61e7b04c08581c4d8208871ec88252410da1ed1050485c7c1862252505544d4964c4a34249292c344414a221789492c20cc6ee217d305e98784c6c4b0b930b594989650a21607043d833ec3da20d090f8682982684b0c0110888c7e2704b16070583821ec16f61f170b8b8f8a26f8b08010bde82f643bb21f7d0f408f71619b62dc585058302a6b8b1e7b064b8ddc2738b08010bde87a0413e60c0b0af98282c2c16162b066d877843efa1699053c4b3162b861f7c9a62c5b64788a2a45041a87ef4577226d10b17827f4168a318506b285d943bde1f6f1f228581c160e087b05bd87c5c2e2e3b849f22c300412920d490bd287dc45a512a4593688fb02648b0d491122c23c42e813c45860087e8418c209490b038341c10f6097b0b7387a9c7d821fad06a64ee16106a2bb90b1782d14630a17650fb78fb046ee217130be94c616180208350bde87ef45df208c30b618570c3efa0b5b0bad857cc17e60ceb0b35832d43fd2170f0f2e8b7e4740a1fa10630825242c0e0d070583821ec12f60b7b0b7387c5c3d4e171704fe8ddc4129a1f030be94e8164ff229790b0382c1c10f60b7b0f8b85c5c6ee2085305e94c0162e92094906a4858241ae20aa893fcc77bc13720ca50fc3857c454913df98b03825225bf30c010fde82d0c6a523ef918fcc5d043f5a2d209f7cc7eb460412ef9993c85c3c56f215fb05fd821ec3cf61fbb0b838241c71f124f99cd8878aa71f31f9d060085d2412920d490fd085d041ae23b798f0482aa256f31fad150c4cde62be60bda91bcc581c3c0e087b053d85c1c3ef6346094bcc2c243f3a094890bcc9ee42d5d3e7984368b9e63ca20d309b3cc218c18de3a798fd68a9e63ba20930993cc2004106a1fe9065a833ac2dd615f30ff9827cc12560c7917dcc358415c21e8093dcc2a8c4b62334095dcc3004106a1fbd05dc8cba441721e790b218ef84460216e70ef3821ec16f60d7b1d0c825141a8a0c6f0b57858e42e820851061882744170a2b70905cc3004106a1fbd13748d36463b22dd90fb78af6446021f7914b08311c148e1e47043d829ec12f61fbb0b7387c5c3f8e0b1704fe89fc42e1e379105b285d043bde0a391bb885c4c18de09d318d882e943f82092495eccfb642cb2087b0afd884625bb308350fb2825942e1e32490ef74c7663f7a08fd16544fb663f762ca90600820d43cb216590ba087dbc127209650ef74d3663f7a3f991e0c8c164113239590afd82fec10f61e7b0b7387c5c1a2e09fd1bb88220c2f3a17d292acc57cc14b53959841a8a5846f223e09159885c3c2d5e1fe91728832d415460aeb0b8f82fcc10da0cab0698834442bf1305991808da0474313f998afe88e6446021f790623821ec3f763a1891ccc30043f7a08991c4c857ec17f6087b0f3d87eec2dce16a704fe82ce42e861741042c878842d5e1e4d0f9185ab45ca13899860087ef452c221190f1c82ce416860c6f18d8820842e821fbb0b3d821ec3cf61e17064b8ddc42f3a0bd2908cc7ef413fa1de705bd835ec74331fad1cf44a86673d20a5d1e604886617e61eaa9e0cc20042f7a16830f1c834e43efa0c6f0ef785d6c17e6088b0f55859ac46912be98b2c8296447d309fd1ef4c2ce42e812de98f7585b8c4bd3080b041d4e7a618020931069882e842e82) (ReplayFast.packedGroup 6 0x3c438ef085ee258871ded0be98f8b43ccd3843841987eec2cf6087b0f3d8785c192e16b31bb88a3f257073771171e8581a4707087304b6827325b0708531e3e4d60e122e0a7b0fe34e60e2c0e0b07043d82dec3e2e17171b41cddc42ba526838b9c824246f392a838400829e43f721f211641c7b843d0134839586829e4789a09990fca4c20e561a0a789041c30042e920cb1055887924196d3b03851c85de256070801041a85d5416ca24029681c5a543bf135038fde8311c78fa087b0bc98c4b242070b4304fe4f80e2d220bf89701c7ef42e0e08870643821ec3cf60b7b0f0b8279c152e27bc9201c2fc4134a16e90550820e2400717bd0fbe85f0c16b615f3056d4eff6129a08bd058985f4c3ba61ef30ff6858f469f939fd8ba485b9c3dce09e7043d829ec3cf615fb06c38221c40fa0aa90b84877a259fb0af30b594d3f6162609ec927ec244c3c2e17d2947ec244c2fa530fd8f3d8591a41fb0d930b594fdf62dce39dd043d87bcc3c2e0bd295bec2a5c16f60c8691bec20cc2e0e0c87043d82dec3c2e0a9710ae87b4a42fb207d05544f9f618021fbd068c82c643e9e1dcf06bc8305478fb0c471c2e8791a68fb0bfb1d2e879ec3c722574983ec24241291207d8528830c27f7b0cb51bb8835542f6927bd84fe8eef66ee2265c95dec7ef42bf60bfb043d879ec2dce1f17068b8a49413f931bd854a85ed2437b218d1f5ecac3456e92ebd860087ef47a820b4d06a6827f42fea088d0ba04b2f63f320d049a5ec21ec16cd24bd8bde87f4c3db60bdb0671877f460792f3d8bc9827f26e7b170d04fe49cf67a5a1ea69d9ec7ef410660ca70f53821ec12f616e70f8b82c5c13fa313d8b598ddc413260bd2971ec21ec3e2d363d8ba4820cc3e2a0c950f178e5b42c72177911e682112487b09c3056187df2507b0a7b0fd34c0f6176616a2901ec82547b8a260c97eec300410661fbb05b387c5c2e8216b30f8685c241b260d1c92eecfa34129939dd841985b9c13ce087b0f3d8785c192e38dc936ec300417a63529058b825ec3c8e1f790bbc821647bd138dd9bb885acc1b260bd2906ec2fec74ba3b6d0f3d82ce44ae93b5d8fde85c1c110e2b1d043d879ec188e09e70fbc85de418b227e090aec244c2d653e5d8f28830c25cbb17d31b2ec2c4c13f9265d8bc982f4a74bb1fbd0afd82fec10f61e7b0b738591c48bb2b9d04fe4e17610f6097b0f8b82c5c7c513f9d8fee831ca5f3b2a150ede4de76129216651dcecd2742c0d2b9d862c87de2673b0d9b052d8c6727b3b17db041d82fcc10160b9b04ad8c6762fba15bc90cec7a4c3ca53e9d85138589c10f60a7b05938225c5de1329d952885a8a453b0bdb180e8b2762be629cc9a4ec21ec144d249d8ae88fc746bd9289d841a8318c19aa1e849f8ec5d243ca20a51052f87c7c15512b1d860085c1c110e087b0f3d8311c2cf6252c9c8ec5ef41646256d0b71484763fa60bdb180e857cc2bba08bb0b994a8764eaa1dbc990ec5c8c4bd9221d853185ccc3bb60bf3065d49076118209909c0ecbc541399281d8fa282712603b0bdb041d857cc10160b4b04ad89d5417792bed8eee8c43267db15dd045182ef44c2a1f629af6c7eb41a6125ed84e185b8a73db0835045a89d546dda0ae29f76c7c2418c92eed8af98292a6ddb337905a549bb64ab21dbc9d76c294415512aed8fd6822b265db08010bde82f6c3fb615f30ff9827cc16b60c1b0f4087df416c20ac3050685e3276db0c010afd82fec10f61e7b0fdd8591c4a59256d85fe821ca72db0c0119d685d043f76087b0afd89e426cdb1fd3059585aac117608f90b998f1b618c60a849636c7f4c2e9a0ccd0b0d8246c2be6080b05ed85aec6f5b0ce3063185cca775b174d0af98586a675b085912d687de27b5b1f790bbc878e4566125ad86008311c2c8e087b0f3d87eec17f62d2c9b56c7eec2cf60d7b043d879ec16f61e17064b8779c415924ad913085a74515b0b5b12ac82ef2415b1fbd04198d4a46ee2179306c985f4c665b09fd0f0985aca7a5b097b058b4b4b62e8208510618494b66daa17409c96c5d043cb209fc9896c5b9c13f9212d843d8785a7c5b0a7b048b4b8b63fa60a5b04ad857cc101608bb041d8ef32785b0b490fe9857743bba2f0c9c16c29ec3e8d282d841a824d4186a09a49fe6c2414156a16449be6c260c3ee527cd84b087a02779b0ce315e6c228c2e6533cd85ca877e2479b3e510b634f7363ef21f13056c4d73616920bbd06d482122539b0b490fe982d2c11762bd50fe44db364a9a08309366c27542f693acd9dbc82522559b1df505a64cb362e8a1ea49166c30042e920ca70f53821ec12f61fbb0b838341c4622174097a6c98346e9b09f30bf98302c2be61ff3050582f6c15760cdb1a2a49536164217d09ca6c30042fea1fc110a6c2d341a922e4d8f53825ec1a0d264d844e88ad4177a1edd1126cc4343b793c4d841a85ef43fa60ce5129a857cc2c560ceb05ed829e418f216e305718280c3f060ca304fc87df4196a1f5b05b98dbd2531b0ca718c6cc9842e81218d844e8a0327d1b1f0d0ba04ba3614b6095b0af98202c16b608bb041d8bbd2791b0c01065385a9c10f61e7b0fdd85c1c17f62c210ba04bc363f92173306658282c3d752b0d97dc82002661b1fc91186cc8043eb53d0d846087a025a1b0863063187df4164617329486c5c943e89310d85a487f4c169608bb1b06cd2d43f91260d84008798411c21e809906c7e9c14f60aa69e06cf4442e812c0d843d85e9a681b08010fb0859843d01280d85a487f4c13e617f30af987fcc14b61f4b055d88ad4177a1dbd16facb2d43f9135f5852e859341802094906a48218444893ef585b9832d25deb22611a2a4dbd63fe60abb0b994ebd63dba2af586b985cca65eb1fc90bd88212279eb0d090f868587269eb0a7b0f03493d61002089d042487e2410e21df10f404bdd63c2e1dd29bbac35346aea08ac9dbac31b42ed92b75852d857cc16b6209513da4b5d63fe61e4a9abaca05418cd25758b2385de272eb1e5d14bacc08443a9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e81041d877641342080b1aa087bac196a1fb30bca8c0742ce226c316f5c86743d3935eb841a87f4c2dd61fdb065a85ecc2dc53eeb8bde87f4c16b608bb0b9989d0c726616eb050187fcc69d7092b053c493ae2f7a22311e954a3ae2be608ba9875c228c2bba16e31d618830a6ed708010bde87f4c14320d4f0f67829e42c56092b0af987fcc11761fdb1f55485ae2f7a1fd315ba8ea8447561f7d0b9185b8c72660bdb0bed87f6c2be60bf30ff98586c11760b1b049585d342e660a790aee8780c139923ab8fe982d6c3eb615f30ff9833ac17b60abb13a18faae579a16e29755c29e42bf2092b067c87fcc2e0a1fdb05714f2ae3bb61e2b0bed8a42a4957080105c5821ac7c1530ab841a832647e5716950ae24bcae16923b0b119549cae10a60c650ae987c4c1189232b8574876f27a5708350b15833ac3db60bdb053c832d42dc609f90b514b8ae106a17550b52498ae1802174906a48252411e217710f04834244e01242b860085d242dce09e70ef3821ec3cf60b7b0b038221c1af60d4904a4878241a1235cb99a582aa24b970c010ba487ef46826228b06a48252411e217710ba0828245b1532cb8fde8581c160e087b05bd85b9c3e2e17171bb882f4c524a1f9304fe4dd2e1a92094906848e92c66970d710ba048d2e169635f10ba54b52e2e9215fb05fd821ec3cf6170704838a9d415512e4b8b89827f26c9717b51325c79542d653a4b860085d243c120d09055489e2c2e81344b85848214c51e609490b03821ec2b8e0a270462831924f17170706438b80c10f60b7b06068808a5b170aa90b838221c190e087b0f3d82dec3c2e09e7054b89a2e6ee217d305898244c7e15228b8fde8581c160e3a23043d82dec162609130b738fc2e442609fc9785c27643d01370b84ec8adca4e170aa10f404ec2e14b61e5b04ad857cc3fe6080b0aed824ac1076290b863c82b8c110a0a629f05c57143b8a1dc10f384982e14b63a0b8af9827ca54170ce90ade4c82e2ec22c829105c7eb472ea3ec10fe189b443da223a49405c20042f8217989005c57cc7fe71f9b069e4bfce110e1e7b04f38ca8c76b92bf384008296c12b615f304058272c3d1616e90be885c847a1921f3867887c4c50460d249b79c20d43c56092b05f987fcc16d616eb10314b3ce10020c79056087ee271e7161f1479c33c43e2637729079c2a942d4a1dd90ff84ddce1612085314314edce3d2a0cb495b9cbd8c3d013373981982aa246e70aeb0f758b5ce17e6080b04ed820ec2d4616e298b9c7ea4196921738b4e8be7412a52e73840d8296c131a0acd05de4a9ce3d8a1f949939c5a843d01227386048362278e7207d052885ed4120a17850b7c4a1ce14c217409839c7f1c69ea16489fd9c885410012fb38af982d2a6f6717750f4049ece45463ec09dd9c352412921f7111d9c34242e813db3854d87db25b67243d0bde4d6ce2d6609130ae94e6ce177a29b3990a8792a636717b105d88284a7d671e650ff28293c4d670bb104e24eace15522b7d0b594cace2e0e2e03043d87fd4194e166706738785c77f930b3841a82d945e653f3384c885f325e67080105a4820d42f7a1619048c8353c3d9e1fc90baa82fc41949393393a1882545bd131338400820d43bba1e9505d8877143f560c6b0af987fcc13e60a6b0f658c14c10d20a910f404c0ce10a609d50f84859925fa70c010fde87de42ef21e390b1c8e4b247a716e71cee821ec3de624fc92e9c20342e8139d39a5e8329a53a717490b8387e1c144e0b67055487c242cca0d1d0b8687c343d713cd38ba487ad42baa09d511be82aa251a70c010ba487ef4106637930f0b8245c10f60a7b0b838571c144e16e70f8b8365c3f8e0aa91bb882bcc3e1216b30b328319412261f390b9c8231413fa1741052a85d643de20d249429c5c1c155130538eec85fc43d493f938b6e8df525f270bf10b524de4e3f7a1dd305e98244c162637711cee8225c13fa0a7b0b8687ce43fce1f4290c9c2b147d27086f1689821ec2e8e08170f0b8c24c7d821ee70af3829ec12f6162705e38944a61270c0105b18dab43ba60bd30ba08244c16260db504288368c1a092d138ae38289c4a2708c504324e44e3f76087b0b038a5e242270c010fde820343fea174104fe8314c4d0532139078820ea442708330b8b82a5c627934139c0987ef248271f1104184e04e3f760d7b1c218d4a410f60b7b0b798264c3c2e1de7172e4cf8e3f7a2ae30f048de8c12920b1304898581c160e39dd043d82dec13fa1f170b8b8eef255c717490fde8de8c1626091317018e774155209fd0bb885e4c704a0d4897b1c2a643d321f9493b1c25942d2a0cb495b1c311c3c8e3503043d825ec16261f17058b8ffc252c71fbd0fdd859ec1af6087b0f3d82dec3c2e0c970ef38ddc465460bd31c2185f4c1326365c9431ce60c2c9130639a4e8785a40c71f95065a4fe8e3cf6088705544de8e744628511a914ee8e3f7a083311518ca8c7d46087b0f8b8ddc42d660d931e3e89b7448b93ea38fde8311c3c2e1f790ee9831645e7932a3992087ef2454708330b738279c10f61e7b0f0b8325c6ee22d230b594fc8e10a615d29791c7eec2e8137238eec827642da93b23860087ef472821f7904c08db425a470d930ae94d48e180236ad1d118c91252473ac305e64c48e54c23dac9091ccf3410693e23850a8263a5c471f13067883524744716070583821ec16f61f170b8b8ffc268470835064c8b40a7047260d0fe84a08e1a9230239a7a87f1a40470ca70f0b82a5c129a3771060e82f4a5787090711bc88f0e3cf60bfa9ee1c30043f7a16750f3a834bc3cde1fef04a68ec0c5d8709a705bd8251a4d870c6d06764eb0e5e2a17da9561c7f4c17b617db0af982fcc117615bb043985cca51870da50f724c30e3fc61f7c9061c20042f7a0875053a827324e870b49041a87f4c3c2a0915065a4f50e100209cd0ae082f324a871f170b594e50e3f7a16e70bf3827f42e1a1f429721c2f642bb216d49321c20d4132a09c49521c3154198a1e249121c22241a39) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db0b514d63e67c6258f92158fb02731f0b49041a87f4c17661fb30b71820ec453a080b0f758256c46560cb49e47cde5416912c8f8f28821b47cf2092d1447ca0f43bf5308f843d8599a411f174510794fc3e10da20871f3c4dc3e47f628e09387cc82c10013b0f85f982e6a561f0b49041a87f4c2e66310d06b985dcc3f5228f105714c43e3fa63a0f0af982f6c701e0bb30b714e83e11760b490fe982ef43b7a2bf70b998bfdc5399380f8bde87b6c17b60b3b194e85b8a5fef0ae906d98d7ac622a0b5295fbc7f4c1ae61e7305718aa541aa535f78b03835224bef262b1cfbcb9342c9929f7852d8e3dc56e921f79f60835327def0d7305314bbde2fba15f306cd49bde15163c311ada4abde3db616a2997bc5eb43ca21e309e7bc20d42eca0d650bb7493de121a164c9c7bc57cc13e6260c987bc78242c9120f785d682d327eef1f870b63826e43c89277786008972c7d8216e70ef3821ec16f6160706bd8c91272ef17bd050182c8c14f23eeb0af9858aa6cef080105a485ef414320a790b15824ac2be61ff30fcd8796c72b52877840085ef43fa60bb311db82864179e0a790b998a3ac2c5523b7840082d242e9217bd0fe988d5c18f2162b0f15824ac1a5615f305f987fcc101609f305a582cac14d615db045d832ac10d61deb04ed8796c129617330f718278c2bc61f37040785f3c2d3e085f04af831f43cfa2857186b8280460a6161f042982f7c3ffe28d70b54827743bba0da91ae68597c2bea1dc506c4832f42bde1ea1043687c4c3bea090d0b6f8777c11be0cdf0bff87afc3b7e0bff0fdf877fc14fe09ff04bf82dfc3efe0cff057f87bfc13be15df0b9e885c47d8128d79bab820d261af0801041a87a044eae375799ab89c824eaf1ddd18ab82a642d453357846a8298a46af17bd0b6c87e0c110a3657053c8eb9c2c55315785a4877742f522eab0b514d95e2f7a089905018d45c3e6e080f0be785a7c10be095f182b8a15e650e098e982bc2004169229171c4b87f243bba0da9154b85a8c153229970b508dc8c1b122eed0fb54a65e10021e8104f9877cc2be60bf305258212c7bf52a978f6d8276c2be60bf30fc587dac2c9625269c4bc20041696174b0fa5857cc17e61ff305258212c11d617f31b9187a043b823dfa9a8bc5ef461aa1fd29c8bc7fcc3eb5291785a4820d43e921755057485da457ce3fe7044e88b9c42d61f37040785f3c2d3e085f04af8587c3bca37e69ff3c7e2453661dbc9bf3c2c74113a085310f34af9e10020c390415830ac2be60bf30525877cc1b121dc10f404879e10020d21050088b9c65ce34e69d73c57cc2bb60a629973cb39c2f9522e78bee82e6c59cf0bf31e554d39e119a334110c985e6251cf080105a4820d42f7a1fd305ed85f6c3fb6083b0af982fcc3fe6080b04f987e2c1696082b0595836ac3ed60b5b049d822ec171616cb0be5821ac3bd60b9b0b1d8792c12560c1b0f4d85cec12b60a79063c8ea84143208990b6c8d7ec460e3fc71c3d8c91c424e1f37040785f3c2d3e085f04af879f41466098f129387d2411aa1755057485da449ea17dd061c8587c3b7a0d8904668348414021de5058e825c4158a0c9904298fa4a4a4f0b490fe48dc8c1b523dfa9093c2004169217bd0fe985ccc539a0bdd0f6e82ba42ed21dbd1263836243b82282784b887a0413322c349fe3c2d2415123587058e8fe1c698e0b770efb87b245c86259b0b4c826642f6e0a770bf28215419e21f13069285f1c3f8e32c7843d829ec3e2e172717784d31e648e24c78400820d42f7a1fd30b99894d4539a0bdd06d987b74176608d50baa87d1449563e47043e8780c187209a105c688d6a7c8f17bd0fbe8a02c1886084305c68c46a648f080105a4856f415d21fc91b9187a043b8209c104344811e470e08009fc3c7cdc101e17cf0b4f8217c12be33879f118882a470f08310fe8827044e15358785a4876f4177a0ae917218f21c3e6e080f0be785a7c10be095f1943cf88c2cba220a9e43ca7344b36169904cc85edc14ee08551ffd4821e2bf60bfb043d879ec3f7609070b53828546be92307840082d242f7a1fd3044085cdc2c020d010664827242e662e430fbe85a64140609990b0185d5c55860ad70f6e8215412e23dfb042b8ffee2fca1e5d10f94dfee3e2e09171b414efee10da0d49069888fee478609069efdc3624114a0c089afdc2004169208350bde87f4c3c660c3304b985dcc15aa0cd50faa856f43b7a0b1d155d8e1ec54f61fe1060885e5c2cae1dd70b0083404199208570f6b8235c1872089d043e85f743ba208530ef289ee43f5a179905628b44c10f615fb04984a9ee2f7a0cf915dd87df4188617d91f6d8beea70f7080105a485cc43e620d89045b4beee16921fc9186d836a444e52bbb840082d242f7a087d0f018580c18721e530580826842d421fc91aa0827741b520d890f4e4aaee10020b490bde82a244e761f7d061c8780c2c060d010580826846a821e5315ad49cee2f7a087d062185f645c7617970b2b8775c126e1ed70af28d12a627709491802824242e812e3b85a4833e47db630db059887e5c2d6e0b77067b877dc11921e77043b8579416123913108d85b743d3a1e530b09832642f6e0c010486877441292242b108989e94578617409f6dc20041692171d064e82e34102617c10f40857d42e6208b10b6689ee43b8a1798986dc200416921e810fe487a6413ba1613188d4ad6e3f9209dd0f4e48d6e7dd62ac30b6a87b745bd62f2a9cadcde542b79295b840082d24106a17bd050c8add43efa15bd05ad85d6c3eb60cdb0eee857cc17e61ff30505858ac1ad60ceb0ae587d2c18160c79065a87f245ec61e81055085a842dd1259b840085ef417b61fdb0af987fcc16b6092b0fbe8286414f12a9b85a4820d42f7a17230b7182f6c2fb61fdb041d857cc17e61ff304058586c16d60b1b049587bac2e9a0a79065a8780c13321dcd05d487e5262371e530f4e4846e14da17dc9f0dc20242dd12e1b8400820d42f7a1fd30fbe82c8c1b321e0304cc8580c2dc6) (ReplayFast.packedGroup 6 0x48a18b248581c3c0e0b07043d829ec16f616e70fe392c84106a32a305db85d942cee085520c052c863f7a75210b3b821543c4a0a2506ac827f41a262212ba90c20d412ca51c0b290c296c12b631750af98202c3f6e08bb041d85b8c15c66e21045191882dc431fd30b9987e8cab0217232310c27dc1b3a622111cf832da9443087906b282a8418716221841a87d9419ca167705db8215412464dc0aa10c22ec561d64218bde8e83c2be60bdb059d85b8c15c60b5306a98200c17065580afe0cadd43b7a3a0f2dc08afdc2be63f2f10b55ef0614961e4b0af987fcc3cb6264ca9e0c20d43fa608bb1b36833542e656dc18fcc828929b8308350fb2833942cee0bb70fcc828943f8e0a7b052387de2a38332cb04bb587062bda1df504fb5fb062cce1e67043d829ec3e2e09173360cddc417a617d3058995e02d5831df505d682434149a62c19ce98587285830b490fe985ea43d9a4780a660c7f4c1866398eaa60c7b043d0164c185a4893d465e978c185a487f4c177a1dbd0f6e82774621a15f3054582f6c3fa2674105715dd0613fa574186898e772ce830ce906b988d2c3f915b41852d8796c12b615f30ff98202c16b60c1b041d89582da8308831081535063fa60bbd1d7a876f2ca830bdb041d8c0742be6080b0f6e9c50613ba514184ad88932c283087b0be3505062cb20d3904fe579063bea20f6b720c2004169238b53e208d15411760abb0f5d857cc3fe60a0b054585fcc19962334be20c200416920bdb061d857cc141609f305a5892d2f0830bed0416877b2d08317bd0fe985b8c15c61fa30bc185ccc2f1a0bb3060d8c854177957818fde88f4c5e79478185d985f72f7030ce113e656e06621e0bbcb5c0c5ef43fa616e305718c874114655810fd185e0c2e6628eb1739556062f7a1fd30fbe8d45c16b60d731376526062fa60bd305a18d972c303174304fe506063e261e24bf40c2c343da239c0b740cc70412614e81860087ef41a32171904db85d3c199e16cf0ae782bf4c90220950fad829743fe62a7f0fa589d52e903172304518fe52c9030b9d2d8051206100217bd05ed87f6c2be61ff304f982d6c12560c1b1387831e45b5e1f7d0bec8310c3d0217751aa056c062d1a367f068882004169217bd0fd6829446bfe52010b7182f6c2fb61fdb0af982fcc3fe609f305a582cac2d56161b05ad82c6c125608f90ba687734179a1ddd0fe489dfc3efa1e03057a9c8067f661e80a900c5ef42e4636ff045d832ec157616bb0af982fcc3fe6080b0b15857ac1a360bdb0f5587d6c3e56091b057187df411f2174d0fc187e8c4efe2cf31e16827d42b9935ff8ba485d1c3e8e087b053d85c1c3bf6293e977fca48c2dc536ff8fe9820cc1a4608a30b0285ccc136a1e55053985acc3e2e0a97043d82dec2bf616070643883024eff1749041a835a415521707043d857ec12620d510ee88313c10c608d50f424f9fe2dc63ac30ee64d9fe16c61fad11df4e9fe187a0968953fc2d8c118615c30b618825416b61f5b0af987fcc19d60d1b0fa58786c3f5a174d139f82dd4437e23bf8698877ec14f61f47060b828143c0a1e5506d1486fe16921749041a8344414a21dcd0ae68348c11461ddd1a8b87f241ad20ad50554832d42e0e0a95043d85d1c2c09273f8ba482d3444420ca70b53829445a7f087b0f3d85c1c17f6293f8554857441261213f840082d24407a382304188904c19222d14991fc2334173a215f046182f0c3b8615c30b618cf7c1802174904a0832c415620a1511458592267bf275f16ef8285467c52ddf85a4820d42f7a1fd30ba78333c2b9e1f7d05ad87d6c2be61ff3067585a6c1b360a5b0fa582aec3d3a0bbd0ede8e57c2fba1fc90fd982ba41969275f8bde8c57c2e9e0ccf0ae787df4461a27549aafc7ef4142a268a9cafc92f417ba246e98afc28544b95215f92a7877d464de3c5e9b2fc350c13f9265f8fe985ccc2d4608bb0af987b6a78bf0c010fde8f67c4eaa0b4b0af982f6c2dc60d2313cf8ec7c7e1d279f860085d241962339f850a88e7e3ca23bfa9ecfc30042e922c9f04a0832c41562219e98cfcfb044515219f850a879242c0e0d07043d825ec2dce1ea704368f27e7d820b4c964fcd47c2be60bdb0b718348c6e3e3f0e904fc20cc3e2e0d97167e4dc7e18021fbd1d8fc34642e321e51118fcf9e43c0a382d0efd4d47e18021fbd05a5822ec7e1e0d19058c85c6416921749041a87f4c3ca23e791277857ec3bf60bfb1258829cc10f60a7b0f3d835a42faa17330b6387d1c120e1fc90bca87814140a0d2304da85b8c1292083b0b0487ba41016094f042287bac189e0b55065a4f3be6bd63d6e9677c2434175a164c9277c20cc7cf23e6f0afd8268c54dd3f6f85a4820d410763d9d040587bac12b63baf065a4f5be169208350b7585e6c3cb60cb50ade87ea42fb93e6f84198f9e4591e15fb0fee8a9be10f625429937c5ddc2e9e3f0e9e37c7f4c4eaa2baf1237c7f4c2e66286f85a4820d43fa60b7306b9832d4673a3baf8fd4856f2575f0c3305d98fd3c6bd53daf9479877ba5b5f0bdb0fed857cc3fe609f304958306c5a9d3eaf85a4820d42f7a1fd30b7182b8c14063977053c835cc16e6092b0ade87fcc2fba16eb18b94fcbe2f7a162b05ed89cbe18f21f8305714acbe106a1fd30619858cc479e16e305ed85f6c3fb615f305f987fcc13e60b4b0415836ac3ed61f1b05ad824ec11760b8b0b6585f2c1536092b060d87a6c2e762755053c831e45c360c351a6348f3e106a17bd0fe982c8c2f660bb30fbe82d6c2eb61f5b066d857cc17e61ff3050582b2c2c560ceb047587d2c18160a79063c89d54419f3247065a4fd3e791e15bc97a7c7f4c46e6214f0b5189d0c3f461edb1ea7ca3ac2e652d4f95418a93c18f1254f85fb8573c142a344e98a7c59541551214f8bde87df44b360b5b0b71857cc55ed2a4f840085ef41b321e0316ca87a02689f370f13154913e3cf60bfb14704a13e2e9209d105ea82aa42caa17b49bc7c596c5ae6095a9dc7c2ef4603a165b0b718f63e17e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbd04298a34c53a6087b0f0b8774c17a60b131bb88b80c13fa0897055485c3414f61f090bb383472a21308350fe985ccc11760abb0af987fcc2c561fab0675828ec2fe60bab065a8ac343e8a4bb10ee28266410257c0986c487c9419696c09844c87f12981309230f975d0263c2e15d2aa04c30042e921fbd0f3a835d4186e16f7057787fbc3e2608530ee98785c10f6170705b382aa43e12091ca3f8c7fbce7e2081eadf8c7ef42e267740a5f8c5bbce7e378712f2054fc618021fbd068c82c64129e2d8305bc537c62e92170704c3877a4155145f1852a831caf3e30c470f23821ec12f61f17058b8ddc413a541f18b128d60c3ba55ef18ba482edc3e5e0b570697830bc145e3413042987c4c79a61dd30f0b821ec2e0e098705138a74c155228d30f848c0cc3f0a1de8bc78c5ef419c61e830b71523c6188e0a47043d829ec2b8e1fc70662940c2dee308010f4085e642d4217b8b3b8c5d342b994771841a87f4c2e6608130faa87d143b8953718b7182b8c78de49710eee856f2dae31fd305de876f417ba2af4b2b8c5a7444c246113210565c63f523ef514e6525c63fa60d73069e545c61002083135d882c4419421e80b738d91c410694e71840082d24106a1fd306d482ec413520db118d9856f4196a1e810bb98dc8c2e6617b904398328c2f315471939e8774ac8e30b650fb285dbaf0e30ca70f53821ec12f61f17058b99b02c0e3080105a4820d43fa60c350fd985ccc2fba093d2b5882da4ab620d88b5d8c36b43fa14bb18bdc8a434138953b1841a82fc42eaa0d89065a85b143f6237c50652556c6b3621ec50fd889c2c2f7159b18400825c43f2a0a010ee082a8c7c0608d10f828338add631dd3068e8d2f43c2d56b18400820d43fa60cb50b7487ecc3be20bf10b9987a042d262f630fb985ee469aa0c38ba58c2ecc621954b185a487f44106262e10bd48e6cad1630b6905a895304171150b185138589c8163087b053d8785c112e3e28a798c26f4196a1fb30bee59cc65b660b5b0bad87d6cd52215f305f987fcc1b160a4b0af58206c14b6084b0ff587d2c15760bbd26188200416920835231887d243bba0da91ae682e2416ca0c09050087a842bea0d8ca318c2004169208350fe487da43f120b890fb2825c414020bc10f068363298630b490fe988ad45be9643185a487aa4175217c4ac18c2eb4cfa1683184868293290631edd26f05c0c63ba232f6a818c21543f321624a018c7e246b9a1f690fe45bf463ca20d04a7e8c20d4168a3c4d2fe059f46121a47d18efa82932f7a317a3045656f46175a6bd184868353297a31fbd0b7387c5c6ee27551058b825ec3d4e0b4d06a682fd46e7965d1860087ef4fda243511bb887bcc3e2e39dd043d8311cdd217ed1860087ef43c2e4791058b5db46b4a2377138289b1443f7a16070f0b991442fa60887064385c4c1a261e7b05bd8279c7e1574d18b3d8d714e0a164d1860087ef42cea1e75058f87e7c1a5e0aef2b8882534194e1ea704d3821ec12f60b7b0f8b8341c162e09471bb8835242fa60c250fbc58d466ee25550a1a8c5f4cae827550aea8c35ec2e816d518f798344c2fa57551bbc887ef2aaa3083305e985f4c1b260d130b595a546485636ad3d288581c160e3a23043d82dec3e2e17171bb89594617a60d930bc98ccb2f4a3374b0600569463e2e0c97054b821ec3cf60b7b0b03859ec190e6450b628c21ec2e0e16e73b48991461802174904a4835243ee20b711e065c1463f7a1fbb06bd821ec16f61e170ef39b2842fa5779185e985f4c2f262e4aa3c8c21ec12f616e70f239ba4297233bb306005ce4618021fbd0beb87ddc163e1f1f0f178797410da3021169085d043f760d7b043d82dec188e0ca70ef385de47a82618106a65ba463ef22be90bbc5da46160e0b7b3e5059a463fa61673046882a947c356a9185ad87d6c2be61ff3052d87d2c54397c918b3b8820c2c0e0b07043d82dec2dce7ca0a248c5ef43d0637ccac48c5ef43bfa1ffd0efc5c246bc821f1ea848c20042f7a0a190f0c8780470616f118651821ca9e231ea904245dc4619462122ab88c7974191d67118f2e8215a8e231e5d045b5ec4612620d3104e885b4468c973118f2e8283aa62320dd147058c46da220b48a188c2aec9a817d11859187f8c10e56d1185b485da457e61fd0aa88c20044c1a38a1043c9644613820830b488c2004106a382313069288453ed411184198311c2c8e087b0f3d87c5c3e4e37711b25518462f7a1fd30b7182b8c17660b2304d982ef43efa1e5b05c187fcca7c14c11adf09204417b6083b180e857cc10161ddd28a0520463fa616e3057185c8cab021fa30b99822ec157615f30ff9828ec16761f5b10f056f863fa60c330451884742dc553e18b9d8594ac7c30bdb041d857cc1016095b1326537862f7a1fd32da0876f44c9a15f3040d82f6c3f1a178d057187dd42f060d731a8b57b86100217bd0fe98f984fec21f7d0fd185ccc114609b305b687db417821ef4b170c200416920b110f5487a0419420b88ba70c2d243fa60d730674834f2f1c315f3040d82f6c2f1a1f8d057185e0c3eea5580bfb0c5ef41806080305b653d8610020b890b74825c4140208d0bdb0c200416921fd338b0830cc17660bdd0b7185f6c3fb6229d05f987fcc3ed20b8b0f258306c17121f8d05e0825c2e2c3080105a49c98417b61fdb0af987fcc3f16310d0f258306c3e920da90bc682e243d420c08b930c2d243fa60ae335c0835cc2e6608bb065d857cc17e60d9b042d85f743e920d3cb430cd2c4192d4861860085d2412820d41065882ac42d621eb1059485ca41702652105de82b741b3a73a0b5d0c7e34180616e2b9d0c20d4fd421f650672859dc176e79a1195185b9c10f616670f89877b2f34361a10f89906843c4a3771171e85f1ac3430db520d0c7c4c58857ea1865b922842c9216070f0382c1c10f60a7b05bd85b9c2f0e1fc73a509d484f9421676a150d05043ef17ca18fde8e88cd9430d130b898fc2ae9430835195182edc464217650b3b87c4c1249) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a31005976e617b616e30671882545ce24970b2dcc2d8c14be086d278c877d4194e0aa7043d829ec2e0e1fa70f338305c145a0c2d1a7e8fc74174546b985a4950a4e6b215bd06d487ea43bba0a5f266c93c642be60ca70525821ec1b120b670af887872f17357393f9c9cce4166e17f70ee787e7cbe320a1ebf9cc5f5c3eee1f4f058f97c6417dd57398f97878bce671473985a78273ce6715b398b4f8257ce6714b39861999a62e67308350fe99e8643c660a73061992e64b0b269390672904e2ca731dbb2248514e614b60c6d0af987c6ad2737e39052d857cc13e63ebd209cdffa48c717e39915a900e484721ddd0ade878f4f0924639ad1c82e3cd4715a39a9f89a8e6f0e26f18a51cc214c6d5a3f7d1e3e9bfa284737439059782e3c1a5e7871278c5d0e6708623d33ff494fc456c678713f6094ba49f525c69278c8207a80730b49041a9c524561a73590ade82b741b521fa90eee933642be61fab067582f6c1476286f065a82b8c19c620950ae18348c3eb608db0ff98202c157617ab23b8950248b9256d8a0ecc30042e920cb10f58987029db34bd1140a83532adb3083323f892fc410a61f130ee98785c122e087b053d87c5c2d2e16b31bb8917c299b3082b05ad88254789a68d93c6ccfdbc1aaa5f58b46cc7f4c15c66f59063182dcc3f460c39193c57d6651ce3f6eb7acc5ef43fa60ae30b7182dcc5e9e3d6f050187fcc12563fb2b9acc2004169208350fe985dcc1ae666590af98292c1796162b067582f6c196a0ae304d487a541b2a20950ae1836242eb66f7105f98280410960c08b32cc2004169208350fc582d6c412a0ae30fed820ec3fe6080b0f25824ac3dd60c79065a826a41b1216a106045616618321e570f5b8233c3c9e36ad04298f1f47efa6fe90ba49e1c479a64749278c8785c6566087b240c52e66100208350bde85a742dca6699060c828642c321e570f5b8233c3c0217010f279fa643b861fb915fb824ac642a1dbcbf4cc363ce6320bbd3b8c877749e320aceb34cc2d24106a1fd32e4c876f4177a64210bb987ea444c23c95065a572663fa60a5b0f2d8256c2be61ff3040582d6c2e76083b11308354c2ce60ae2b04cc770cfd92494927e857c66ee326f198fd69af429e33086d15665dc66194e09a7043d82dec3f7616e704a39bfa296330be11ae65cc6614b61e5b0af987fcc3f16090b0f258302417c21f88aa8cc770c3f72162b0495857cc3fe61e5b1d075c4668c221732a88cc21b43bea1e5111105f866106a1fd30b4e85b94453a0bbd32b882f7441a97a198ba48294cd7d21f37040785f3c10be161f1b568214c78fa3f7d37f49e1c48e923cd30f0b821ec2e0e4819851382aa4606660198f8485cf4c9517fe98600987a43f796fe9860087ef43ef21779069c824e472597be98b838289c66e56be98600820d43f7a23d334f48306416321f1904ab826dc129e08532f648593c3eca53f12c545a7a618021fbd39d495ba4c3d316750f3a87fbc129a085306538e1743d4d56e99b568ad8cf0e27ec127d494ba4f1d25c690f2754ba6180217490fde832c43d6209770bbc834e413fa0b130ffa82fb2f1d30c01041a87f4cb8d21f790bbc9974411326e710bb782ec43d2a76690b9987acca6d25d692bc087fd43cb2512904a654da63bc66a690fe28b0c42cb55d698ba4820cc3ba63ba30f0b8245c1a2e087b053d879ec2e0e1f17049387c9c155237710b59825542faa17b4bb34c22ec157615f30ff987eac1756281cb534c778c12267f090fe2878f43f562c9d0ade571a63f7a08531e69961a43ba60b1304fe834e42ef158698ba48785c10f617070ae38289c15521f0906329fb4411894fa9860085d241422161104eb85de41a722bbd25d4c7eb42c6173a9841a976a4ab521e573ad482d5abb5308350467834bceb530ce52c54556a6106a36ad3c38946a4b1520ce50fb282edcbf9151a98ba4820cc3d6e1e4f042991d2479a61e17068b821ec3cf617070ae38289c3e2e1f2705548ddc43e123033063282314c9521f3d26e485acac9536b0914e987e149be158a9860085d24117a56c922e4829b4a8127529065887ac4176e167704bb9fb04e2921f1304298ac3417da1ded0ee9950a43bea09170f59829ec15ce163cba94d7f24e2922b0d15ba950a43d660bdd0ade878f4c2515129863085d02c25323d33c389b8a4b1124e28b714c5b5ca5114e298ba4820cc3e261dd30f0b821ec2e0e1f170b59988a413ae6488b114c5754911216630fde827f43fea1fad3418550a63fa61733045d82aec2be61ff305ed87d6c412a3f2f0b718e5dc6a2d5fc98ba4830bc145e0b570f898214c79a61dd30f0b8345c10f61e7b0b8387c5c3e4e0aa91bb89d7249b930a550bda5d726106616b30f9e97bc28b930c010fde82c643e32095704db8593c129e08532f645fb26437a22b4af64cf34c3e26086518318774aad930c01041a87ef4158a0bb10f4a9d32416321f1904ab826dc129e08531e69942c410c974c98ba4829b48a920a2f05db82d5c1a5e085311e99e1c479a647490f0b821ec2e0e15c7051382aa4118a3eeca3a4c5d243f7a1dd305e982c4c6ee209fd17018225c2e1a0aa9053d825343e1217670576824728a9351090f5982f74e492494995869c52613e61df30bf98302c2be60bf30ff98282c19d60a5b05ed8216c3e960abb066d88254a6e17249860085d2456ea15bd0f1e9e124bf120ab10f58825dc10a640490f0e5e12618021fbd0f3a835d43fde0853050e9012616ce40b10bb357e26180217492944828442c220d8104eb88f4cfd82787104299f62410f615fb0fd6878c2fb131fbd0419822f42b8e0a270f8b8365c118a16b31bb88575417a60af3168983194122e0943053d827f4100e0ae7058987fd413e20bed0bf6820742c7a086d052654a2647a678712c449d22410f61e173f848774ae91317490b839922615522fdd04068ca52b11357810ffa8ca5291131dd30f0b821ec3e2e3771104f5fc263f7a0b132bc0827f42e1a221304a682dec15da08e7050e5ac262e92) (ReplayFast.packedGroup 6 0x9f7354a55d562e921fbd0419821b4caaa55550bae833743b9e1f9f0fd7827f43bea1e510b738b03414595555b92a96e52caab0c010ba487ef412820d41065882ac43d6209fd0efa85b9c3dce087b053d8599c2ece41d905f682b742ea615bd0f1e87872e4ab0c010ba487ef42c821e4105088584413fa16e7043d857ec3c6144558ba487ef410661715064a87d3c163e1eaf0f8f827f43ca216e7043d85d1c140a0905044c8348c4f295b95860087ef4d52a086d338a859d43cea4594becac20d4140a1e05054a82ad41a4668790b715165618021fbd04ba836bc3ca25a95043d85e9c145a162d056e8348c2b7a16e305ed9ae142be673591ff956a56d28a1748b54ac267cce294a95843685934a52b16a7314ac79ec17f63e78be4ac30042dce1de7043d82dec2bf60ca706bd859343e1a689586989225618a21740b84ac785c2c4e0887064b82f1c15523771278ac27543e12272aab8adefa42e9167158fd682434a62a75150b67877d4e62b71150b2654c563bba5b450ade9cd641a7a216b286287e6aea2b17491f6085b9c13ce087b0f3d857ec110e293eb88ad9d142e915115860087ef41a9a0ca70b5387a9c134e087b0f3d825ec16f61f870b7387c5c17f60b1704a38bf4c6ee209310bbc82f4c17420b4306dc55056cd4a1e65340a510565c2a1ed2bc0ac79443d46162cb40ac2674100217bd38f285a74efca0a190b0c82f3caa326be4bbf2c5ef43fa649c50f718278c3c6668a4b5f2c2004106a17bd050c824643c02170106c782f94149e0bb10f4a8271410d60bf30f058592c2cb64b18b8f2db694adca7ee4b0f2c30541b1d41e5860a87cbafdcb0c152f72c2edc16ae1f2f0f1796b12adcb4f650400820d42f7a0a190b0c824641afa1fe50ef28293c3c9e1e951f5987eac10d615f305f9829ac12761e2b05758596c2f720cb50faa8a73415260bbd0f4487a929ecb7ec938a48ac3456ea75650600820d43f7a1e75058f87e7c3fca1de5057787fbc3d2a7e8531a25d596e2ca49652cb28779412ee6964acb2c7794143d696584eb96b1292cb1de505f75c5961802083526329b1942fae1f4f378c87f943f5a7e81065385a9c11de087b0f3d87a543f760bfb3f4285d041a620c510f8f5b196828a53a4a632c30042e920835065882ac43d621fe50fd69bc64121a1677065382a9c2d4e1e95043d829ec3cf67e8505b38799c17f609f7048e834c43ea67840a9d2dbc642d4e1e7b05fd8d804b5896da58bde87f4c2efa1ee304f18578c3e6e080f0be785a7c10be095f060a87f943bca08af0af78587c626672c50b2f59a96106a637905b2982942f9e169f042f8257cc54b099d351c50a962e121f0d3758825343fea5780ba52c30043f7a1f790bbc8316410b223e8b452c5a7412a62173100582ceac14b0d9d2662830043f7a7b250b3a879d4163e1f9f2392d4d1412997b258ba4820ccac4a73450fae83374166e17f70ee7832cc3e5e4d258fde82d8c3f5a6f1904868329c134e087b05bd87eec18ce16e7050b8251c2e5a2fd30bbc8250c1ac55625860085d24106a08330b8a822542fae1f770fa7878bc3f5a6f19065382a9c2d4e1ea704d3821ec14f61e7b04bd82dec3f7616e70fe382fec162e094717e9912143ef21779053785b6416aa0cb50675827ac2be60a0b0f8585aac3f360d5b3ce2826141aa21f510b188348410421740bce2c318c92e229cd0ade527163fa6169d33628296cb93215f314e688a7416b608bb12569c462cd8b1fd30b4e92ce4fc315ac58ba487eb4ce8a6f18b962d3c6410da16a70f3d82fec1a620c511e4653316f18a0c1905a78233c139e6a38bc62dfb24e2922b0d15ba9dd14ae8950c58af98fcbac18b17490b838319c1552173d0ae8832b2ee8b169d304c55d16eb0a4b44b3a2c329c5a7e16a6bda2c2eb48fa15b458eee9e1142b794b45a0a29cd16de325345b022820cac68b0c010ba487ef42cea0975061b85bdc133e094d04368329c10f669458b838319c155215d10b9e87cb2828b0b490ba4820cc2eba1f5d046e83374166e17f7049487ccccb721ddd0ade9e114412a0b5b0af98292cf90a09a906c4857c4121a62c1378c5e1163fa66b850b7182b8c11460d732a1458116194e1ea7043d825ec3e2e0b171bb882f4c2fa6478586c988572f70b0a4d3ddc82fb2d70b08010fed87fcc12560c79184182f643bb2259b06cc87a02eb0b17490419832a42e2a1f15044a832542fae1f770fa782c7c11665f04bf42c20d42f7a1fd30eee856f4f90a15f305ad8ffcc412a0c330faa8f13464f22a9b05ec87df2f90b08350fe9833ac196a17732a148228cbb714485841a87ef43d2a0d95047787abc3e2616250ee9835645e795f05840083004106a1fbd06af9bc642fbe0ca7055385a9c3fbe087b053d879ec107e1fbb067d85b1c1b4e0b670b738201c3f8e0ae705fd828fc3c7e0d3f0b9f90be42be60a4b056582f2c2c560ceb0af582f6c147609bb2d7c882542b8616c30bad87d6c17e61ff30445823ac3fd60abb2738836242be217f10f40858343e8217410f868337cc7f21ddd0548856f410d21e3d0f4a836541a3a08ef0f5785e4c3e26162506ac827f2c7f31f1f0b7a821b43bea08df0b6f879fc18fe17bf0adf85afc197e1f3f059f824fc3ea21ed105af82984187e16d90b1f85ee42ebe089904f89ebe63e261624ad7cc31e415c616d90f6c85e8c188a0a6ea17cc2cac2c360b5b104a8577c789a15ff0f57823e42dfe1f5f045f82afc137e0bbf3fbc8f9e43e3d7f79845e823343bba1f4d0b1e87b7c11fe174d0bbf82b7c3f5a0d7f043f859fc2dbd63798ba4820d410660d9d2d9c91ce4f1720ce53f649c524561a2b75383c9cce43e2a089505f78214cde320ca7313c821ec1496094b0513857cc1016086505ad834ac2db22095063c589e6194e1ea7043d825ec144e0b1706328774c2be21f1306c482ec411dd6879841d8a39c61e170798ba4820cc2eba1f5d046e83374166e17f7049487ccc143e08532ddc5eee61626373caddcc7f4c8d720c3305ee856f4cb72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf1049285f1c3f8e56ed843d829ec2e0e1e073aa656bb6129e28f30b2752bb63fde28f3057754bb66b1e62ed84eb8a3cc2dad7ced8bde8796c12b61ff304058306c10766ba0a276c7f4c56ea0bbd0ede82f74a84254293076c57cc1ae63960bfb6c5ef43fa60b7d0bbe87b8c13c615e3069982ccc3e6e1ff7040785f3c2d3e085f04af831f43cfa0a330f19980341772634d2916919b4163a416d30b6821749d1a098eb0b6d79b41069416d841a9b9b4bcdb0ce533365b9b6acda085d3c368263aacdb624d3336c2174131d466db6d6989b43cca0a1526368f88ae4db16a905e8931d2c4db083526d6971b2f8db30511f60571b6bb5a098f2636de1b42d524e8d05e882a7498e9786d840082d24106a1fc905a587d2c841a15f30ff98f4ac1496162b06b5833ac17b617f319a0829e418f20cb517b187e543d021ec50b5083622bb5b0a893a065b6b61ad255aca6d6c3394d01a098eaad6c5d24106a722d04c7833947d820a230b7387b9c13ce15e70ef3821ec14f61e7b04bd82dec2ef615fb05c385d1c164e1e170b138221c168e0c9705e3835ec155237712c5687f943bca15ef34868587ab15b08352396964b414d615f3067582f6c7a560cb50b718cd04152a0d231e39821ba8e5b0c010ba4820d41aaa17550b0f8214c4e5615d3044485ed43e2617410b34829a42caa080d0fac82482b25b083317c98587c10a615d30f898244c118a16b30aea821942db231bd193c598b6106a0d55061a8a39c15c628770b715c8b615123386a916d9b34163a69cd06b492b342e92083506728ac343d12098904f9877cc2be60bf31f6087eac17b6166b0b738279c2dc62e2b043d879ec1a46161f0afd85d1c164e1e17044382d1c192e1de5042982aa46ee215d30f89857bc61561dc5043782a5478e569cda7668263c561a09e10af085fcc3fe61f4b35a689c829d9b0a1512c75db3610da1df51e4f59b36fe9a6acd042e94b34131d6acda96692b36131e3e2312c754b36106a0ce51586827cc2be63ec10525833ac14b60bdb0b738279c177a1dbd043d879ec15ba0a87044398dd2fe9b0b4925a68263c561a09e10af085fcc3fe61f4b0fe49ad362d524c74a5a6c2a247c46165d12c758d36106a408d22a68799419ca654d04c75d536155216090b245953610ba540ca2a6d2534131e3e230b2e8972a929b0b4905449b6343e92624d1586827cc3be615f305f985e7414b6166b0ede82ba45f26161f378c87794f0e1624d840082d24106a617521c6857cc13e615db23c687fcc2ed616eb0f2d87f6c196a1dbd057187da414c61f8904a58202c1a560a791b85831e28f1b08010f25824ac10921f89053c831e43b823272a1c6c2d2414960a5b113a5b636106a788d274689c841696420d0af98292c2c560d6b067582f6c7a560849053c832d466822a72a746c2004a51a1ff30bf98792c125608490fc4831e41b623272a946c2d24106a16eb0f2d87f6c177a0ae30b7187ea4196a0d55143b5e23616922b0d04f0857842fe61ff30fa59a832811b0801058e9a8e43cca3e230ff287794142a0a9d0af78587cd21a590d139082d2c2e961f4b0af982fcc3fe6162b0b3585fcc60a630830f4c87a02b21b0bd131065a436106a175505f88be4c14d6166b0af982fcc1496162b0675877cc196a2b0d184187b141b116a0db10687f22941b0d0704bd87a9cde31620d8b5495052841b0b4b0af9858ac14f23897063c5d0364416098eaa06c20d419ca176504c79db442bdd680d841a85d941aca38f30af758036a1ea08aea006c90ac65457ff5acfa957d2bfeb1607131893fd63f7a1607068382c1c7446087b04bd82dec3e2e1e470b8b8ddc43ef2177936a082f4adbeb0c0115f487ef2ebeb1fad14ba557d610ba315eb2fac33a43b7945f58400822843c1959f599518588c104616e704f38779c10f61e7b05bd857ec2c0e0b8706238221c1af66af4bd7acc4ec18015af5bdc082002d5eb0c010ba482174c8a20d4904a489b4476460a2105048368442fa0ad8b27ac5e74e9a265d0bc7ac57542d6558f592278591ad1eb17b505c9829542d6550f5860a8248c8ee940f5852d8796c2be61ff304f982d2c3c9664c0b3bac78342f1947758bce87eb4121a36ad378c9dc64a2295375b09a876f2c6eb0b490ba4820d41ad20ae90fb482aa4196a1789054a97cd41362165f04b48cd0414a2086eb0bac2d2415d217691ff3579d643e20800b73ac20043f121f8d0f508decacceb1fbd2f9a8ca8c490215fb05fd821ec3cf61f170b238345c6ee249810bbc531d618021749041a85ef43fa65415046191cd42efa1ee304f18578c3e6e080f0be785a7c10be095f04ce8248c3f863ec1045785b9c3dce09e70af38779c19ca087b053d879ec12f60b7b0be382c9c194e1e17057d8211c2c4e0887064b82f1c1af60aa91bb899cd4198a161f2d6a8597c626615ef0ff287c4c45460a550f1287bc42e820ad10b8487c3414c217b50eea85ae2c96b086d331a512d618020b63042885d0473fa0c8d0eea85f541ac60aacbf9acca8cbe6b16e7379ac21ec2bf628e0bb9ac21ecae6b15fb069859cd63bca4f14a39ac20042f7a4c35060c828642c3208cf209a82b3c3bba65353a9a8248c1b1d7535841a833943f7165358b15824ac2be61ff30fcd8796c3fb615bd309ad25c415c54135843682674bc6b1df51f6085b9c10f60ca7127b598d618023be10b738279c3bce087b0f3d82dec2bf6088706bd970d61a622c21244a530d61b3a1749041a87ef4fbaa1e65067282d94981243d531ea8248c3f860a230517878bc171e0d2f04fe85b9c3dce09e70af3821ec14f61e7b04bd9c252c7ab092305db50f5612460b56beeac5d243f7a09230fe18288cd1aa1e2f05c7834bc176e0b570f97827f42dce09e70ef3821ec3cf60b7b0afd8329c110e0d7b055492b54b5ab086d0efa893da95ab0b2f0eee9f3543f9e1fad2a6a5f35666821e91055182f6ce9ab3bad177f5535618020d3104988214415a21740b46adfb24e2922b0d15ba8f134a62a44552baa8297c2c6e) (ReplayFast.packedGroup 6 0x17470fa3821ec14f637faa611c7d1c14f61dfb197b5908e17220868a211c21ece81178238ba487ca4c5d9682397c8857ea90470b49041a87f4c56ea26f7372182a24bb8615bd04ee87ea417ba1ddd3741950a415c60b730fd1832d449d60aeb1d878fababb870b49041a85ef43fa60cbd33a1830cc1ae61e730bb982b8c17b617db0fed820ec2be60bf30ff98202c13e61f1b05ad894d42f960a9b0b1d824ac18361e9b0b9d87bac18da0a79063c832d43d2a09a937a187c7491861e030b01833b29187280b0609833b2a1870c010ba4832c413ee339f0fdb5bd0e2f7a658324c18b6bc3d3967438bde950a4565e3f2f0af9827cc16961f6b0fcd822ec8a860ae30fc1831e412561ff30b759040a8a8717db0fed820ec17e61ff3040585b2c12561eeb053c9390c18f16e4385369990a9c8708350fe99ce0c2e656643841a87f4cb6061ff30bf98312c3c961fcb0515824ac18d60beb060d87a6c3eb61e3b0b9d829e418f22047234185b8c17b617db041d857cc17e6080b05a587dac117625350b6587bacdd0615bd29c1830cce7071795106754e0e106a17bd0fe985ccc3ce61773065a87a54f30665838f298580c2c257983a4c18b6bc98ea1e9ca4c1c5ef43efa280b062182f64171a73590f4e5ba0e16920cbd0fd482f743bba78d8a341c2004169217bd0fe98280c3efa08431f9787e0c2bb217d905ec857cc15c61e8105a582cac2c3625350bed827042f821dc105f985b2c163609db2b8182ecc3f522a7aab81c20d410d2179533b885a8ab60716eb062d87f6c15760ae30b71959f4da0615f320815b40e2f7a1fd30b158fcbc14f20a032881830cc16e60d7314ad8bd3aa2071fd311e785cca82075e0324b8856f2bc070b49041a965c43fa57603840082d24106a17bd060c828642c321e19048c8795c3d6e0b4f046787b3c139e1e010b80859f410f2162b0f15824ac1a5615f305f987fcc10161f0b0fc582d2c13960a6b045d82c2c17160cab043582e6c13b6163b0b4585bac3cb61fdb04cd82b8c2dc6657d3d7e8303c19ca089d054e927f43e92726ca4fec2d243fa61fc92a7e91df4f0fa16890ade82ecc2e660b730631823442dd17afd85a4820d415120a1535be87f2481fa1e712a7e85d941aca0a4f14798793aa9fb1fd323be856f4176617dd0b998204c66820b7305e28dbca81fb0835340e8293c2eca477d0ade879b42cda0bc4a3bec2d24621a0ae91af55adf6106a1fd32abe827742b7a681d06b98293c2e66176505388990aaafb168d0f4e595f6169208350fe982b942d3a1f1d0607929f43e926a7d2b3e85a8c18660bdd1b3b8d7aaacfb08350fe98328c1b2a3ef50b995a9f63bba6534a53ec2d243fa61fc93c3e991f4159e08a31bb58c43416e60c633348591f6119a1df5383e5e1f61692083135d890b045415707d841a82f447e1e0d910bc7857e419460c3518868f5baaf7b08010bde9faf41432161906a787b3c10f253bda9f699b72c77b0c010fde87d34121a1fad378c897dc3fea080d04fe85d04148627d4b4dec2d2c3e9615f30ff982f6c3eb65cdcbf5edbc74cd7a1e65050a98274f57a7a5cb35ed6f741b3a62bcbd5ec20d43fa61633049985c3c19ca775cb15ed14f4e97a095d0ae78327c2f3e55dcba5ed62f42c2a174f048f8227cc9b958bd8ba4820d410667a5d0bb283594f67a1f5d046e827bc143e0853058487874aa7a0b66bd9ec3004967a0b412b1e52cf62e92083339ee87c54112a08ef05f79afb416120a272a9ec21ec2c0e37b4a29ed8274bc7a613d39ee820d42e9e763d0507584f6106a16153b1e87c3abc7b0835044f87a3cec7b0ce53d2e558f62e9208350419930f412ba1f5d046e8227cf4ba0d65050f9f0f610a60b093e6e87872987b0835241e85d3c3e9e15cf3d2e85d941aca5aeca41ec5d24106a08332aee858543e2a0895064f9e9741aca0bef05849afb454920a26adeec5ddc17ee48613d2e5cf76106a55dd048f85e7cf4ba0ce50bb28359495da0c8eaaeec20d4caba41dd069b8ea8456ea176506b287bbc89ba0c1ea0eec20d4c9ba7a5d0bb283594a5d976dd8ae987ad42cc966dd8fe9858ac125615f30ff98796c3fb60bbd0ede9d2c42dc57cdd952482d9ab9bb74dd05de9d6743b7974dd852d8a3aca73964dd85eb8d63a89bb7f5d3b688fb042dce09e7043d879ec2c0e08873d7a5fd761af625e53a685bd7653ca1fc33b685dd762f7a2743067585bac3dd615f30ff98202c16b63eeb0495820ec4e5e1f7caeaec20d42eca0d651ed787dbaaabb0a9b047659576106a609d2f2e85c3c19ca2743067585bac2be61ff304f991e32bcbb08353d2e833942eca0c57068787c4c94b97a5d95ba82ef48b3a1dbca52ec20d4873a1e5b04ad8add4686a1ff3040585d941aca1e0f0495820ec1a1e0b0f042a82b8c10a617a3330e924743c2e09170b78821ec14f616e70fe38fb041a4a089906ac821e42db23942a9cec5ef4f9da73eca1cec2ef43b7a0add0f1e926748b39759d8fe985b8c17667260a2cec7f4c9982542930768c432933b0c010ba4820d42eca0d65068782c3c10a6661d0f0b8245c162e087b053d825ec3f76170705b385b9c3cce1ea71f6097276893a17ed0b7887bc4155242a50ba05127618021fbd0ffa8203413fa174105468890ac13b08350b478ea8419ca2b74b78ec2d24106a0ac90b6485aa489da1e65067285d941aca486106ce96874161e0d0f050787c3c191e1e8f062b96472ca3b16e70f8b8fb047fe1591d842987c4c923b1749330e8785c10f61fbb0b8385b9cae2a0aa91f6082754c031661d8ae98774c3de627b2ad0ec5d241066481d0bae87d7411ba0a1f04f78214c16121e1d0f89833c416ce308f0ef65e0763c0e0a7b0f335a0764b1e76d0a40ec5d24106645ed2af6900762e2a1f15044a82fbc9fdb08ef0f89833c43c4a17c7043d8289cd7db0853058483192e7db68410fbe54fb62c56092b0af987fcc11761e5b0fed9d7b6dae20ae2aaf6d8bb495da358ea2f6c30042e921fbd068c87c6412ae1f4f04a78593c3e26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x920ab85c30043f7a1fbb0b7387c5c2e8209fd1bb882bc416b20b13049087dec11f60a7b04bd8245c12ce4414a285c3004e4161f0d3305829441a6215fb05fd821ec3cf61fbb0b7385a9c2e823ec11c8a5982e2e924ff30554820342e0e087b29795c82ed01616d12405834c414a2085127f95b02e8166090d3c059502ebfe60a512405834c2f0170c770ee89a02e1262480b8afd82fec10f61e7b0b7385a9c43ed5ff3b88a9d4541a994ff3860089c042e9157f3860085d24142216110f08824443f5a1e310afd877ec10f60a7b063387d1cfb2a0899053c824ac3fe61fdb04869ef4415c549f38b83907cc10f608512b9a507ce180217070443821ec3cf615fb0b3d99bce9c660930a379c2b54127a2a9b0fbe8a56c472a0b5aa979c30042e9215fb0653834c42c9a0a51042887c344e0164f3860087eec16ce174106848247291e70c010ba49d5cc19621eb10594827dc10da6d730efa820d4fae673730ff2877942cee43b304bb5cdce3f7a787111e99fb04f7097d73851187f0ccaa96d73844e9430c196d7573860085d24d4e60a110b08824442c6e086d0efa9e9cc3c621dfb05fd829ec3cf61fa70b539e054149a170d392a5e9ce14461fc3392a5a9cec0e61f1f0f28821b43bea2221051187f0c88a96c738436951ca98e7174938998972aa8e73e793239c57ec17f6087b0f3d87eec2dce16a72839cfb045d7960738536956ccd76647b333d9821ec2dce3ec1351c59ece2bf635eca3d9c29447e3a2de519595aece106a1fe50ef285bbc103e43b38baa934ccbb670a7936d9c31e413321e991be2556ce3ca2511904368fb04ee6a16e6b4d9c77d410da083d0516878c4165a0a4cbf59c7f4caac62535053c857cc2d320bdb1f9782b8c2dc6334106519a4cae5670daf27c9888043eae1eaf0fdb87eb4ba6640b30657992ce3ba209310afd82fec10f61e7b0b7385a9cc1673ec1378c502ce106a08d53599950a455360c63057182f6c4b3615f30aec94f02d6671fd306198d7ac42d61ff30aec824ac18f15d3385d79b4ce3bea7932a699c58ac125615f30ff991df479dd7933be4a8fb04e58969339a8b82dcc49d571339f609f1b413ce17711fd15f8ce12620d310fc8938ce3da21740bb19c7eb42c9956338bb785a64153237c4bd19c30043f7a0b41068c82c642e321f1904ab826dc3e9e0c41057e9434c3cca09b515ba980cc3f1e3c4d3da98283c2fca164eb019c2d242e9208350f7c93e4c3f920d6938698283c3bca094f05f885d54cda60d8904d89e74c15521707043d85d1c2c0a0d230b7182f6c74166b84bce9d444c14a278930ba38331c14f6087b04bd8281c2ece1f170f4383224f9260968b369c20d41496164b0f258252c2be60bf30ff98202c13e60b5b0be582dac2dd61fdb1af5834ac196a0ae3053c8bd8c690638a0b869c2a24cea550d3841a9fc4c2c9e176515ba9ad4c15127b530fc799d4e14da323f27405ed4e19325563053c5ad4e16920a0f1e2687e3c9f261fc906b485d2410664b93055485c1c3e0e0c87043d829ec16f6174705938205c3c2e0a070b1385d9c152e7d951bb8879442d9e090d3e2982ad43caa16b306c982cf410ca4253864483472f8a70b630b0285ed41a460da306aa85b8c3d660913154d82f6ca85215d312cd857cc127a08930fd1876ec3ee54f9385a58332c2be60a0b05ed87aec15c66d030b7152e4e2e92083304148595414a25113125885d1c3e8e0cc7043d829ec12f60c0705138349c16ce1f170b9387a1c6ee258930bda83224f926096925498244c2dda16b306c9833cc3c394a93a1118364c3faa1fad2149c77443c617c93841982b74187a15bd0b59878f41b26090d068e5e24e3e8e5112ac49c20cc10a608650aea85acc1226422328895fc4e10660ac530898283c789a1f8f0f89821542c4a17c70fe38209c10f60a7b0f3d8369c3e2e0917046387a5c6ee215d306c985acc97461f4d048687eb4b52a5113852882812c2270a892a0987824a4255e1385a48acbc3dba0bd91f97856f418f215f3049582d2c3fe6477d0fe45484e2e920cf11afb821ec2e0e0aa92609c315450460a24aa09d604c18aa0b71183982892b0277013067887c4c50c5701385a485d24106a083304498214c1b26094f06b28f7e410f617070f8b82aa42d660d690f5987f24a852174b0fa587d5417e61ff30425859ac1756208ea2f1c2d24106a1f490b549208c3cca0ae5067285d941aca0a6d37b15bb8e2e0e08870643821ec3cf60b7b0f0b8279c152e52e2a571c7b9c112e52e39f6098d42c5c71749041987d7411ba0b370bfb8773c3f3e1e8f04f78287c10a60b090f0e82d9c2ece087b053d8581c18f64b90b7b1dc58ccec6557cbbb1c7a0474160bdab3b1c5a6c8ac61e9abdb1c20cc3f761f17249192e4414aa20fd1cc150d8ec77a1df5278c821b44bee1f0d180a5558e2c56092b22b1c57cc3fe60b5b045d87f6c68a97163bf519598cae464263058782fbc13ae176f0f899cc8aacc70c010ba4832c4156216b10b3b832dc3f6e08550f899788a84c71749041995c8c88c617150f8a822549fda1f0ea231c30042e921fbd3bd1859d4186e0aef064787c4c19e24e230b3395bb43ccd77a3a2d18315c3c1e0d0f0f898215410a673a2a5d1c268cf44573a38ba49288c3c2e0d17043d879ec2e0e1f170f9382aa46ee226cca2d1d868ca3466b22acd1c5d24106609d50aea8eacaa3471f130b6b5868e10a60b0933915fa8e180217490fde820cc2eba08dd059b85fdc3b9e1f9f0f47827bc143e1faf0f898215419e21ded0b338799c1ace087b053d82dec3f760a270b738245c184e0d2506ac8256413fa17410fc982424197276dcab91d17b4141d67239cc1825228e471f131e7b82bbcd647315f100a9b88ae6471749055785dbc10aa0cf12491821ec2c0e17c70f12833143b8e1e7b04438c3dc155149238ba485c1c2b8e0aa9066287824bc4730730f125b88e60fa2776a711c30043f7a0d750577833c417d97a2384198ddc47f3a16b2a511c574c3ba6377134308fb028447) (ReplayFast.packedGroup 6 0x90d0fd69bc64901658bbbf408329c1a62087b0fc88bc8ac1770b490ba4820d43fa6083306b4985d4871a1f690af987e24621a1e4b0f5987fcc2dd61e5b05de82b742bba1fb305d9832d43ec6094506a282d1411860d9d2f1d9f8ec11ba0cdd059b996e2fc77663b291d578ee18021749055887ac4d58209f6b31dc30042e9216410f2087ca416ae723b860a9a8e2a477543b0fa782c7c3c5e1eaf0537830543ba2363caa1dc30043f7a583b32e5920eab0771f8f341dd44642d9d483bafed830543f9e082f0597821b48a155fdba3ba82cbc9fb7090d33c55df6e10025cdb05a585d2c3e9615f305f987fcc149615eb040d8296c871a084b0b3587fac2fe608490fc49526c177a1dbd3f6d9246c3f1a178d05e087a843d017edb840085ef43fa61619048c878042e02167d06be878341b1a0d6d0afa8f0b42ee61e73055283022b9b708010bde9446ca936529b060c858643c321e570f5b82d3c119e09cf0f0085c042cfa0d7d342d9196cceb67b5b06c759d6e106a0b453a0d5ed6e182a535b39ad9146cc6d5735bbc8d8292aa6b7178d06c68230ce2b6636b042487e2414b60bb10af8857cc149e16ab05359266cd335715b85258592c3c9615f305f987fcc3bd61e5b05de899343bba15f4a32dc2d243f92438d0fb4857cc3f1217eb18868592c3c961e0d05f987fcc1b1a1deb0f2d82ef44c9a15dd0afa5a16e3b7a3fe7052d8796c2be215f30ff985aac14d617eb0f2582124ceea08c305e18363cc3ca0b4924cd9e66c3f9230b3374d985d416d21e4f05138361410f668eb04275e66e17620a4f34cdc3674cba1499b863d829ec2c4e6e9b05d88293c1b3a74d0b74dc2d243f9230b330ba82da43c9e0d8504278214c3daa0a390b3254a6e2f7a589b248d876f43f1a178d0fb18300cb635549b840085ef410ea0c7506c65626e106a17bd0fe99246c3f1a178d057187d8c1a8a0c032d8d82ef4c6d60acd05d98f63c2c955b1b84008296c2cb61e5b207a857cc17e61ff304f9877ac3c960849373a82f042be9451b852d9e46e2be617eb0f065a46e13a23b30a48dc270c15866730a88dc306c14361ff304059786e3cb6094b300d5386e2e761f3b0ff98282c3cb60d4b300d5686e63826f18b50dc2d243bba1ea905e65486e1ad21fc8b10dc2004118216c10ee65706e4e1e4c1ab60dc317468254c1b84d69d06e1786436aaa0dc2f6c3fb6083b0af987fcc10160b4b0f258256cc037636b0ede5006e2fba09bcbff5c344414615feb8bbc9b7d43ef14febb79a87eeaefd70d0d0f2655faec8e628e0b3f5c7f2411aa0cb4bdf5c2f6c3fb615f30ff9827cc16961e4b21f5cac34c9817deb847182f6cddd61fdaa6f5c2d243e926b4caaf5c774440f965eb8afd88374f3d7087b0b738ca8ad3d70c5d2ad9527ae11821790b8f5c7d14178951eb85a4857743bba3517049e87f22ddd715f30ff9827ccadd72b0d23c659bae106a081913a19f5ac71ee0ceaa575c20ccf3e20d130b59857542f6a082504325b3ae3f7a1f790bbc8e1d42cb20d391a985e3ae10aa2cbcac75c7974eda168eb86238ec0a91d70b730b995c3ae3fa65b6b061991844731e301cafb5c20d4c6d60b650fb29ed82aed717bd2da0876f4f1c2310cadb5c7f4cc8422e8d1c07972647a9d636ba01882d2286d70bb93eb5c2d243fa657bd058e985ac2f92161506a78227c2c6609333d5e9dd743cca5d5cb0b5c20d4ec064a6b04ae8327c7542609d15ba828542eca0d650f778a3cc183d4a6b8ba4820cc8bc65d2b0bae87d7411ba0cdd0ee787e7cb6561e8f050a82d24106a66ab04f785d94f6a62b7527c987f2495960a5f32d59f0f4143e17552f09950a4127a46cb057185e8c175a090d0b968319c14ce087b053d8329c3dce21f6b2d5c200416926e4b0ade82ba4127a4d332a14829e418f22b2f1af587a642fb21ff30bf987a02cd570ac53e558287c16121f130678877b43cce0a7b0f0387922f9570b49041a8359456ea7eb327c987f242eaa4acb30558acbcbc260bd92699831e2c15708010bde8dbcc14f20c7905ec87764429e0a0306cc9dd8c2dc55b2b85a4820d419ca3c4d15ba93e4c3f924acb29a5574ae106a7a333f658799419ca176506b2998ac191e1f0f05878343c10a61f13330e8785c162e087b04bd85b9c3d4e60b2b315dc0acc8563cf704bb8275c3fde0cf10f89988ae1a9216070f03821ec14f615c73db187f1c5485642bbc11960ac8e4661a2ac15ca3cc2ced682b85848214c1239702b8ba4900741065602bb5f68ee7452f17fcb8b28834c2bf9717490f0b8245c10f60a7b0b8385a1c1552165130e55af2e2bf60bfb043d879ec3e2e0d171b415f72e7b3a22d519ce5b72ee06268230b225d72e2f7a2d0d0fe95972e2cea1e7539a5836bab3970a270b13821ec14f61e1725715872e2de22914a0e5c241cf5e97ecb85a48add4fd664f930fe4835a4be9672b2a365c7f6cb0961ff304cc8d3aa959708350bde87f4cb996216b061991bcab99708010bde821f47e5e15f304f98586c2e9a624b041a832f4ef165429056a9612c3f460ae2afa5c30043f7a418b0b3a879d4e69640b30fd6879bc3ba26e810b265cd2e952a099ea9a5c2004169217bd044e9b92c2b7a093d0fb482ba4a8524d3333698d7ac14f20c7906c487fcc3b8217f30bc587d6c504d6e4b841a85ef4197a778b2a148f67415aa0ae30b71934cc5e9e0a03053c5892e2b7a310d23be8228c3fe62eff0495829e418f209c10bec87a02b09717bd05ed87f6c4b3615f30ff987e8c3b76092b0fb98210c18f1778b841a91e2c3fa5678ba9a29ed128f170c3305d987ecccc5a28f10b715ce2e3f7a242b1f608dab4f4a21607068382c1c7446087b04bd82dec3e2e1ea70b8b8ddc4129a0bd30f818bcf283170c010ba4820cc91e66f0b0f8a832542fae1f770fd6902cc14de1dd12c4585b1c3d8e087b053d857ec194e0c7b0f73858c410a217410586887dab1171645042285e8c2db20ae315ca831e281170a1511055fc2e3f5a090d2a055bc2eafe61fad36055dc2e16b2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5311056756e5e169215dd1b8a8273413221e8d278850e5e17c25e270424883742ec63e790567857742e9a3715350d82642d32f1fd30b99829ccc12e08353b4b825141a8a084f3d0b85e3aed2f44970bc790a5c19c6709705518213c159e5f352c7a93fac5fa54297841a87f4c2ce60b73063182a94196a491704275125e5fe6689706319225ad12f7097244bd685c109d7097841a8335415096097841a85cd4146a1f6505b28293c3c9e52471e368213a8e2f08350fe99b05c2e660a733b0b8213cc3ca7e17041a87f4c8c2e178f06a28cd0415c654e705b982a94196a49178f2785a543daa0a3921238293afc2f1f6505b28293ca48e1e4ebb0bc20d4128a0c6305715185e109e7a1797f99685e62460c470b239044410f61e7b0f5a87c5c3e4e74a6b60bc7f4c18664ce70bc79db9cc3ca083505499f79cafce17350fb285b8cb7c20a4f069182b3c10aa1f9937e855f9e3fa645e70b7196f841a4609b30bd982b3c2b8a1e513c758293afbcf17470fa3821ec14f61fbb0b738291ce94945e7841a825142c6a084f05528793c3daa0a3904299091c5a26087b06238c48aedcf08350b728354c16a617e30ef18293c17ca1f990f4982c9491e21f78be73c230ce1ce7f3505675339e106a0d453b885539e106a1fd30619859cc15c61f6306a285a8ae1cf1fd3041998794654616e704f3821ec3cf61e17064b8ddc4face1ddd0aee8c2cc2e661e4f06ce829cc10a635b2beb3db59cc4cd5d679b38825e2dacf1fd30ba69699c18660c63042787744c3ca32a30b738279c10f61e7b0afd82c9c110e0c9706188ddc41a2274a705e682a8c2f1d5a67841a87f4c2e660a6304a296f82c4cf08350571825141a8a0c1504118588cbb4d546785a485ef43fa609f30ef985fcc2be60bf30ff98206c14b61edb05ed87fac3e960abb05de876f43ec60bb30b99824f43f921ddd0b51821f4180645f504c65769e3f7a0c190f2b87adc169e08cf04e78213c2f1e09fd32f58bfcc2dce1ee704f38779c10f60a7b0f3d82dec164e0a670b0b82e9c192e0d7b1bb896c9c159e1f4d19f69d29c2be60a5b3b93876f2e94f17490fe9820cc16960a6b045d85ccc14e616b30f2a85ed43baa1ed505548793c2d5230b2bb93c5d243c7a1dd12af5906ec18615b278f288e8c2d64f0835057182f6c1076301d0af98202c13e6095b0ede9409ce24e0ce504918363c1a5e092f06ce9449ae24f4cc12a105449e561a0b8f059787eb4bc695e27841a9dc1c3cca1735051a833942dca1f6505b296d1c177a1dbd056e878f4c04e4c0906ce8248c3c5e0b8f0697830bc145e3ec10f898214c2dce212d330e5409e2bba2becb013d571c3c5e0b8f069782edc16ae1f2f0617828bc18021749042985e747efa3529377187c4ca68a7ec10ee98785c10f60b672e4e5571eb38e1f4f0ee79e71e2f3a53f0ace3c5d24a38e08a90bce998eaa38f174904199b31c2e2a1f15044a87ddc163e0bef04778214c2f3a1f1320f88774c3c2e087b0fdd8289c2dce6df504325b31e898e4287273d91d1c2f3a4a38a263c30042e920d41055885ac42e5209770b3b87ef42f3a08532ce58f1f47efa42a1053259d1ef68e0b48a3a3d93d4dce17b478fa496432b68f17bd052d8796c12b615f30ff98202c169616ab05ad8306c2db6083b05718338c11861dfd28a3825f4a93617c2a8a3c20042f7a6847060c858643c321e570f5b82d3c119e09cf06c78793c149e0a8504279491e3daa0a392123c20ccd9d60c470b23821ec3cf60a270f8b87c9c6ee268f525755a11e180217bd0fde87df42d060d8336c38346412ae09b70fa78773c171e1f790fd68311c2c8e087b0f3d85c1c17f63a7904988cf54189d6d87860085d24d90e6187055887ac412ee179d042982434de3239d3048e5861ed50e1e2f069787cbc185e0a2f0bce8214cde325bf10f538f4b4cc396a87b14382c7ce50f0bef0bce97c62c50f5c872143c7e7cf90f179d3ff45721e9cf66e7ab643c30042e921e410508858443e5208a904eb87eb42f3a2bbd0b185421e10020b492a589aec4106268b10fe453c1eb21a1fc8bb83d506cefb66dbb2bfd92c1c18320ccf39fd52c1e106a7107046182b8c128a0b452a838233cc00e590704275541ee7f61fb50497859bcb20f557b1df05a41eee32490784ce9bc62e20f410705a78347ce7f54107a5039981c3f6a0837057b82e7cdcf5560784369b4cacc0f73fb0f2b87adc119e09cf373d5281ec00e6c0704979cfeac40f0c0106a682d343e1a25d2b603dc1ec3f6a0837057b82e7c880f1fad3c03c3004121a179d378c9202cb1765ff2b003c2004106a17bd050c858641b1e0b450bdc55fee2c56092b0695857cc3fe6080b05a59786ae7f70c010fde9c1ecd1f659fb068c82c64171e0c15049185e74de322ec304bc567ee106a17bd387d85f5c3eee0b1f0f17830541246179d0fd69bc64194e09a73b8c821ec16f61fbb0fc385b9c128e74a50bbc8bf4c3d5e0a6f06a289b5419c61dfd100185a0cfd020db8b47dc5ef484f61fd2b87dd7deca1f71f9f06978248cfef7179d3d5d57dee9cf6677b05db98f542f3a723ab3bddd5ec16ae1fad0bce932ec106a08c31f6082b8c2dce0945043d820bc2bf62a78babdc248cb2f5557b8b73995ee10f615fb1d3c5e5ee3fea23e8acbdc30042e926e7b0508858443f5a179d04869202c2c616e7b860a91dd29cf71749041987d7419ba0b370bfb832cc3e5e41e5260485e749a49627b862e9cb1284f7607b052d857cc16b608bb113091aec3ec60b530401826cc3efa0c930b995c1ee857675bb3548581ee16920bbd0ede878f4ef761f49305d5deee3fa673bb31b58292c2be60b5b14e6879cc8d7573bb8fe987d2c46961ff30f3987d6c8d756dbb859d8becc9c3575bb841a82d1485762b7505ad87d6c2be61ff3052587d2cc6d561bb8bd6999d2837744b505545faee10f61e7b3f4087eec17f617410fc8834c28d77226106a95eaee18021fbd0b3a879d4163e0d2f060a91c928577083505dc82d14412a7d6aa65dc3004bdca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc15373d859d43cea1781067e8267c129a4a95065382a9c3d4e09a7043d829ec12f60b7b0f8b85e1c162e09471bb88f7342fa5776f8fa498832aedf0c010ba4828442c221637043693c6463821630a9b7c7eb4c6df6d6f065385a9cfd767114b6b7c30043f7a0b4d06a6820343fea0d0d05868b4c2d2df0c01065387a9c10f6097b0fdd8341c12920d490fd088912ecdf15e90f7485872ccdf0ba30616519be1692083505dc8339498de15f3067582f6c196a16e3046a8cc3441294c6f84f982d6ca8df20952ca7591be3b7a1e3d265782d24106a6eaf255787ddc3e9e0b1f0f1787c7c1b3a5bd1060a8329c134e7719043d82dec17de1fbb0b738251c16ca0b553a5285de499820cb50f5785b64fdae0ceb0f7587f242be6080b0fb4829ac1276083b04d29e3c415256eaf860085d24142209110b1b821b43bea34751906828b2955f457706ce978ecf95e42af860a9cd12f95f0b8f06979cb14165d4caf841a83394e0f64cc115868f714412958af976193c62d15f1749059485ca4182a179d39a2502be10660d9d2d7b82334f5760c15373d82acc920e4d25065387d3410f60da6b997c2d24106a0ce5104a8570c2d860b5b0bad87d6c19b615f305f987fcc14160d8b0525858ac11560d6b06758366c17b6088b0ae5830ac1a760bbb0fa582aec18160cb50fe48ac34c0e1522f86ce8dab4f79d422fb5e782c74885e594f05c7834bc176e0b57265d510be177275f7331d83054f57673450fbb87d3c3d5e6f192fe7c329c134e087b05bd87eec2dce09473a525ef3e56c623d33a525af3e2f7a1fd30ede9f35c2e6608bb065d82aec2d7615f305f987fcc10160d6b06758326c17b61eab0b358216c1a76089b0f9582b8c2dc608f90bd18218c69aa172306018200cfa9e0bb9040082d24106a0d3d3a708f23c152675f733a3831b4a7ee1f69064296bdc11da16d904d8821c418e21e810fca94c3c196a1e65243085de4148e0a7b0fe391bdc2e9208330b8a822543d5e6dc104775f53eb29e0b2f0fe782e3c1a5e69eaaaa7c248cb29e4c090bce9793ab29f2b0d3eb55a53e3fa609f30bf9857cc3fe60bdb055d9b75abc9f63d521ea878bc3f9e0b8f06979fc2a8c9f1ddd0551952dab49f6b272f135a93e106a4eb73dbb9ff5cce8e490f0b6e9a13c2dca4c110ee187b0c8fae34d5061a9f9dcbc4d684f840082d24106a17bd0fe995a3c621a15f306ce8346c17b60ce3136a9e3c458da0c631a6a8f0b42e6617fd0ae1823543ed20cbb055d87734ebee0bf30ff985a44cc76166b069d85fcc3d020a932987955dcdd1e1e2f39a25ba3e2e92668f05949cd12ad1f68372a5b59a3e10020b49041a85ef43fa6310d0af9836741b160a4b0fd58346c17b60ce3136a9e3c418c634d51e1685ccc2ffa0bfd0ffe823543ed20cbb055d8773417e61ff30b48859ac1a7617f305d587a041526530f3d5d9f43aa61f083505b287f6413497d0f841a87d148a1e550f0fb28fcaaaa1f09713c8785e228a1f1f4f29f85e43ed21e690705f75a43e94724746a487c2d242f7a1fd32d7b98f8419c626d53c7885e8c18c634d50b9987b0c2ffa15c305fe87ff411760cbb055d87aec2be60bf30ff98282c1a1608ab064d8296c2cd60d3b044d8332c3b7a0a93063687f2411da1f690438831c41b220bf90ffc82c14505a55773afb997dcd3ee53f7860085d242c2209110fd6824342f3a3774bafbc773c3f3e4e7ab2fbc30042e9209410594905dad3ef41f70fa782c7ce50e1e2eb0fbc5e74de3141f7a37b830bc165e0b8f0697821b4121a179d276c51bdef38e7c87373d56bdec5ee17dd0ede82e6c17e6165ab17bcbbdc621942f7841a87d3c163e1e2f0f8f8317410da1df505a68329c134e7719043d82dec17de1fbb0b738251c16ca0b550fbc85de4196a6df50b4a823baf6ef0b49041a87f4c3e4634d52f139f9dc11aa0cd50b9987aec14160ccb2783555de3bca0c150517515de2e920833046e833742fee09290f9983174cb714177a26382edafcef17bd23db9a9dc3b7a6a91052d8c5d43efa15f3329c921dad4ef627711aa82b8cf9ae229cb13bc20042f7a48773e6b85d2c3e960bf30ff98222c3d561f5b0fbe8360caf6d4877840085ef43fa617331a8b832ec1b060bf3044587aacaf6f098533dbc2c843ea147b785a485ef43fa61f492cdb857cc14b60bdb0ede89b5419d2093d0b998d45c19760d8305f987aac130959b78bde87f4c16b608bb0edd8c4343efa17330ede9124462e94eb78bde87f4c2d3a089d065e99d1cd06e54b70f9182a8c673a7dcb0af982d6c11761dbb0fbe912442e6554b7840082d24106a1fd32f1b857cc13e60b4b04e585aac2c36093b045d876ec3f92173306318338c3ee617db0fed8f67417e61ff3065582c6c3c96174d389b82da42ea21e810b489886c3b9a17c105e087fe4126a0d88b89bc5ef42dd2098505f88210c2d255e37840085ef43fa60d1b05ed8ce7419c616e316368318c69aa3c2d0b9985ff419760abb0ee682fcc3fe616910ae585fcc3d021df10ba885ba2d06f0835046a83354785a29cd0af98ce72ffaf1fd3067587bac2be6080b045d820ec6f5947d785a4820d4cfd67ed711aa52f5e3fa60a5b04ad857cc101608bb041d9b75eec2e1732a6ebc30043f760cfb14395975e14b61e5b04ad857cc3fe6080b04f98792c3d16340d28435fb5e106a0b4b0fa5857cc3fe608ab06758296c17b61f5b065a995c419c678f10b829624440057cd785a4824f49e0d6cd7840085ef42d020a190b0c8786412321e570f0085c042cfa0d7d3e7391c5cb6ae08350f328279417ca1e4f05278c2cc3d2a26b2adabc20d43fa6083334cb830cc3d664ce70bc79195c128a084f1dae8837462460c470b23821ec3cf61f170f9385acc6ee2284f05ea896b440fa0c310bda858e4180a3c50a32bc20d4bf2e0a350fb282d94149e1e4f042a87e642e920bd13ef38bfcca48e084f0642835443ea20d69055482944a22616f906a3821ec2bf60c30afcbc2f44872e579717169ee5aaf2f17630ba696e5cf72f) (ReplayFast.packedGroup 6 0xc78105de601062f5a65eb124e858c3bf03080105ed87f6c65da15f30ff9828042dc20b5b060d88f84bc4da781bafbb6e038f031fd30b7182b8c17669580edc0c248d37030c5d36f77ae06100217bd050c85864169e09cf060782b3cea6a0d8f30f2b5603070308010bde82a25a5020a190b0c82d3c139e0acf45409ffd5f301d581b2f58a3832b03265f0fe9830cc1ae6378f0ede7e606106a0d8f0fdc85d941aca0a4f0f27821556301f1818f2e91373630308330f28b9a0451c215fb0efd85fec10f60a7b04bd8351c3e2e1f47045385be46ee209050bda8268cf1e9e6818f6a82174b4a237710bda82c9c3e4e087b0f3d87eec2e0e41cac540c7994102a1fb906c774a06173ab480c940c30043f7616c70ba0858e43c89fc81860085d2419620ab104fb87edc18ee703111fd8312369030c010ba4b02052e020a110488858dc3beab8818436a5403b103f30105a4662066c0215fb05fd87fec10f61e7b05bd85b9c3e2e0d1719518d57b81030c010ba4825041a820cb1055882ca42e520a150f248581c10f616e718cf65c073602dd010ee7b1c063f3e1faf36398297b76036541458082b8b36031f4f058f87c7cd8e61eaec580d8b7cf37df301bfffa08043e9217a905eeac005f002a200c180c7944cbd617ad06987740618021fbd6480859d412ea099f06d7879442f5a95018698877ec14f61fa70b16828b41a460add180e85b8bd2030d493c0e857b392030c010fde9022c1a320b190b8c85b3c3f1e0a150ba4879453402097906238291c2c8e1e47043d829ec3cf6097b0b8387d1c17f60d071f2e8281412921ee918a766806106a0b8f69008c8fc2eca3bfb06788593ba40365410b718348c463da20193069a53cd6fd820185a487f4cb5ee0c3305d985b8c2fb6083b061d88a7417e6080b050582c2c12b6098b32fa911fbf0030a8b0f458262c2be6080b0505822ec12b60c3b3af66c0063e16088b0af982fcc14b60bdb065d9d7b2ffff17bd0fe982ef4603a0a5b0b2d8796c12b60d5b0b7182b8c2be60bf30ff98202c141609f30f8582d2c10560dab053587dac16b615db045d82c2c171616cb0be5821ac16d6092b04b585cec3d1609eb3ae598efca5fe46111dc785ccc100616730b2954bfe10020b49041a85ef43fa6517f1dc785ccc10fa0a030401835cc2ce60b73348898dfc3e926b7f05d482c44196a1e8125df87b94b77e174506d282a843e421fd0b5bfc20042fa20831059083342c6ff0b49041a87f2488fe631105a8820e4b2fe0cb504d29c7ac3f29597f841a824d4f77e53bf0be2545fe10020b49041a85ef43fa60c330591826cc2f660a630fc182e0caa22787f0fe4911fc16a208e905b487a04196a7bbf04b287d142f8a0ac12c88511feac7e0800bc3fc2004169208350fa4821a416221e8105cc96efcaf7e0cb50fe28cb342da957bf841a828d4977e7bbf8ba28a30ab77f08010b90945c2977f0835321894efe12ca1f44b1dfc2004169275bf0f40879c43d5236ccbadfc200414021ec1231f85f42f37f4f3f05a487f4c3dba09dd365f935042e660a5b04ad92f5c1ae60b730af98202c8a7209f30f8582d2c13961e8b37ef87f24c62216e905a8918fad97f080105a4822ec3d7615f305058342c15160a5b0665876f4f182453f0fe49bf7c19d20cc1164a53cfeae7e553f37ef55cfeaa7e6b3eb39fc2f6c107615f3040594502d67f0bbd180e8296c2cb616e30af982fcc11760a9b391f9fd84771d553fa71f914e48a7f0bbd0ede82774621a0c6d0af98226c17b61ff3218882b8abc7f1e0f363982a3a9c7f1edd229c82ef2ac7f17d124f587f428c7f08010f408234419821ec104185c8fe10021fd30f6e82ef4603a0a5b0b2d8796c2dc60ae30af982fcc3fe60b2304d982d6c3bd60a9b060d97b8416da0cc10f7a5bf7e3fa649df0af9822ecc7be1edd05de8c0742cb616e305f9826cc7b6563dfb6ef820ec603a080b38a05b77e2f7a16e30571935042cb6378f05f98300c1006555ca4efc7f4c19360bdb376f85b8c3dba09b30fb65bb7e2f7a0c9b0f6d82f6c2dc616a304018300c11d96adf8b6e9a37c177972df841a85b94fa3d62df8b8e9937cfabe260b2d7a5b37e2f7a74810fe95d37e2c0e79eb2ffa5937e2e3a635f2da09f57ab1bf565f0b715a37e2f7a1fd3052d8256c2be6080b05ad822ec107616e33a4082b8aaebf400d2ffa825241a920c010ba4878241a1236ad1ae558d7e2dba301d35c05f57e2f7a1dbd05de87b7413ba576b1886857cc10361edb05ed85b8c15c616a326a0821f418060cbb04c682fcc3fd645f4ab2fdd72c15c5665f8504881928cbf0bfb10e085932b4bf275505a587d2c199615f30ff98282c17b61f5b0f5d8c57c11860ae30b7185e8ceb964f9f04b78774474f215fb043d8369c18ce1f4d04868abb29f3f5f351f605de7e180217490fde95dbca43e519f0b3a879d41aea099f04a6821b4194e16a7043d879ec2e0e0b6705fd834c4126216513b3782aa2933f1f4b38cfce45c4129519f841a9cb14146e165f0f4f82b3c165e171f0f7b8317c168a5b1f3c8f820d4ce3e315f054783394943e4c6f0ff9857cc3e960abb204f87acc3f5a6d6f065387a9cedde087b04bd82c5cca39409f841a87f4c2e667cd71eb78ce7415aa620cb38fc20d43fd275f5054756c7e106a1e653c8f98c7c3fd2431eb18fd347c863f0a1505475f47eb6d670eb26608a2b29a3f0a890ef287f94103e691f0b775e47e180216ad31b75a47e98de15f306759287c3fe61f4b055d937acdc3f0b49041a87f4c3f921755065a826542e667cd719ce5287e2fe61f5b2a375487e180217490fde820cc1a820cb10f588210413ee1df5278c8329c154e16a7043d829ec3cf61f870b7385f9c3e2e1e6705fd9076417da1fdd0b599dbbc16261f530ef2827f474f21663068682ae43e855def85ca9bc42dbdf0c010ba495dbcadde4aef060a8350419621eb104fb877d49e320aa7053d8799c83b20bed0fee9dbbe16263b3cab77c30043f7a0d19058c85b3cb15e0d78a577c30043f7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a7388a879ec3f223230f208c30043f7a41f35408821ec3f760da7063385b9d15c1a8118ba4857ec194e09310698859342ba20d1105ba82aa50ec20a5105518783bbfc30c010fdeb7785b3c20d19058c85c643e3209b7057e87eb4121ab3e14970821ec2c0e0c47050a8352419e2164f7ef0825e4171db3e18bb8af7842c9efde105c78205443020d48fef0f438486d5bde18bf29304bbbc30c010fde859d43cea09750b7b87eb42c9a0ca70f53821ec12f65a95068385dc4142a0d48ecf0c30042e92f6e1065882ac4402a0a48f8f0c30042c0e0907043d879ec3f760bfb3379607863f5a090d0406828544bed9ee18600857ec194e0d31061085933edc3a2e10fd682434142a0c010fde898ac485625f70b0387fd410f61fbb06d38319d15c317410fa687b4444a23bd4c970c369c3e9a5a94d170ef3843f5a090d04069cc5379c31f915670829ec3dce3ec0d670c77ec6bd9cce1fcb082f654ac1f4e1c330830043f7a8f61068c85c6412ae09b70fa782bf4141e0b8f21b5b43842c9e17e50678928341a91d0e18400820d42ecacf612ab18dd3415460c991fd987a042d8208c143b073d86b6021f8ec7b0c30042e92c7610508858443f5a5a1b051871d87bcc2db60c3b0c5b8c7cfe3bad05ed76d87d6c20c8f54307ad8618021fbd70b0a45842cea1e7506ba825343f5a0aa7053d8799c2e922221388a831a44229ed6184289dc2b5ac30b4911aa8cd0415461fc905ed877743d2274d4d2b0d558c19323fb36cb07e586aac60c990fdc765861002083519a082a8c193216951ce285f6c11823e14c8b0d4dbc1801e161860085d2419620ab12506829237cc31fad36b7779863eee0b1f0f8787eb4dade0ca7043d87eed2cc1d6618f68828c32cc30c013f4085d04142a2d20c330c30041772e2610beb87ddc3e9e0b1f0f87820543f5ab261bf408b484531a6d6ef130c30043f7a8461068c8255c136e0a0f040abb1863f5aac618fbc8311c2c8e1e47043d879ec12f6170705fd8341c41818461860085d2510c216110fd69686c1261a8618600832dca6dd8861860a9eaecdcf64a0d1041641861512c121058e82a742d3a089d7d5082ee4ebeee5a104669a37daf421f4f049190abbaf4308350419830555842f5a10fbb82c7c1566092324838329c134e7719043d82dec17de1fbb06d385b9c128e74a50fa68bf4c3d5e4d250537878f416aa15bd0aee9193beb43092339a26d6862e920d312a6a8ebb3cb43fea1060a8248ccc767abb4dc087ddd7d42709106538269c10f60b7b0fdd85b9c128e2fd3053789b54642642f6ff50c248cadddbea18beb87ddc3e9e0b1f0f8f87abc182a09232fe7960c3ad43090d5d5065a863fa6310d0b99859cc3f462b02fd50e22859141baa1b3c59ed14176a16b504da8329c154e1ea7043d829ec12f616e70f8b8365c2d2e0b174e5082cf599419ca1841985acc12264ba2e650c7ef41b260af30f698598c6cb994a184f985fcc181615f30ff98282c17b6d8a1855d8336dd14316e3366f82b8b9143c7416b9062286106a4c6f06729287cb29e15f30ff98302c19d60a5b05ed87d2c18b60abb050585b8c15c60cdb366f8f1bbae430b49041a878bc3e5e0b57069782edc171ea12111aa87f241ad2dd2139a2879943fca1de50617828bc2d2a1755065abf48619d63e750f75774862e923ec10b738279c3bce087b0f3d82dec2bf6088706bda44841551c521860085d343f5a090d0b2682dd43bea080d059785d0415461ed13ff58f9fb22430c010fd69f8cb42435e4f265d704863fa653bd4a109a37cd5be5be105de876f43bba1e3d339f85b8c15c633410b91835cc1b3a34d50b998f0b415760d690ff985fcd7842594f742082d5c1a5e0bb705c7820bc3f9e75f70fd69142b78430bb93afbb30851842ac21a1ea998eb984363d5345763086aa9e0c15205787d3ce6899421e4e08c5d4177a1dbd056e8dd35f38285c146e082ee53782092337579d7ddc0421f4f058fbaf03c0430c010fdeadf05d78216750f3a8267c2f5a1e4d0b539c4543cf6165119186df0618021fbd068c82c642d9e0d790bd68251c16f609a7163a66f07b5821748f5e0dd7dca1ea0c150491987dc106a0ca704d39dc6410f60b7b05f787eec2dce094705b28bf4c99826a4f0537637073182dcc10f1782cbc3e5e0b5705db82e3dd38185c19a069b903f3835e7524189d6750482df80f4e0c21b553834f9f3c03727078382a1c14c6082d5c3f9e0bb705c7aa30343830bb977607070618021fbd0b3a825d4133ebcc106d77bb079d821f57556073b0618021fbd7d6083464163216cf04918305416f262950b237eb062e9292c16d60c2ca53583172931eaa6e0355831faf0f5787edc175e1f8f325a989eb25830c010fdea73042cea097504cfaf3063ca2b880ee60e63041a5d9cc1860085d2551820a110b088795c2c6ed8c15260a630416ada4c18436858c417f61e7b0b538b1d3b183d281062b66306b29e218d50a06a3062f7a838175c0ad10410fac441396f829b58181a0c19d3c825bb8183964147a087c7c3ca2ef4150a0878bbde830c150491883746bd98f418ba4820cdc2820bb96da085d7498124576e3a0c2d243e9216a9239a99d1bb683eb4141a082b8bd6830bdb041d8c0742be6080b06ce8256c12461dbd2fed87994e24d834185a485b8c16469541052d92f5c2be60b4b049183674a4766747290d655063fa60bbd0ede96bdc1ae66d71065d82aec3d760bf30ff98282c3bb617f306658298c1246422ef0a0f590542830835263783394943e15f30ff9833ac14b60bdb055d82ef415c64caf123775906d3d60b2ecb20c7f4d04825e7504f9877cc2fe60c0b2a33857cc17e61ff305058296c17b61ddb055d8336c3b7a16e33ae58fbdb04837ced34de82ef43b7a759d2fb58b5d43fb5cc41852d8becccbadf441dd80b62036883f0416420857cc13e6f8416220c2a3c18ba6c72fc20d653c165e17ad0bce951cbd0831f0f2ca7878bb90830a5b05edb0103e0830bb953c087c7c182a1e5117f9a01038083) (ReplayFast.packedGroup 6 0xdb5053d8574c3e0e0913055482e8d58e1827185b187ad42ba6091305d19668d58e3083d0496731c67d3a9330c638c5ed47d3a08d30432751c62e9208330f28bbec410f615fb0ba3878c485260a050ae88313c152a0ab50f2a85955de620aa904a787c1c190e0a7b05bd8589c152e362504327bec6180e1707051382d9c3e2e37710ba482435976208290ae88c0cc78a24c2304a78313c140a0a95779872ec62e920aa90b2a828143e8e0cc7053d825ec2e4e09970bdaa7284167a0d930aea9094b5b6316b504da87f943bca0cd30b278253c121ac1b10fc787944140a174706639308c10f6097b0ae88301c16ce1f1704cb8322539420b3d068e706c6106a16957798afac6189e1dd1042285b1c10f615fb581863ac6106a0c990b4a829e42c5634950f1569ac62e921e513818857ec4962087b04148f143d5630b550f6c8d65395630835050a8b88c2c9eac6105c782d14412a176505ad87d6c2be61ff30455833ac17b6172b525885b3cbc82d4b18b53879ec17f6e330d258c20d4119a2a7f0fc782a8c2d2a0ce31a118dd541969c8b1b66f85b8b11630835104a83394e0f60cdb16e28ac334163fe910456702c62bf6263147987fcc6135a15e133ad77cc62de60b9305e97bcc6106a1ed905aa8c9e31e631fbd0afd82fec3ff6087b0f3d82dec3e2e0d1713457ecc77c6217d2dd98c2d24106ae531066a823543f921f4b210687fcc2fe62b0cc998c214c10c9e331d7289c4534663480b7e989b7bcef3dfd3186008fb042dce1de7043d82dec194e0d7b0b26877d4101a16373379794c7a2626eeb5c98714c62fc216570feba45837263e9310bcd8796c8035e931841a87f4c2dd61e5b065a87ecc1379d131841a87f4c19d60d9b052d93cc3026332b305547f8c6133a9160df18c244cedddde318fde9a5441065ee3185e1824bc182ada314b18b28c4a45e09aecb18c20d4128a0d450b37826bc6246ba3186ce8ad8bb46308350ff48223c2cba315ee518c20d41b3a36ad15b188f4c5fa6166f32e8833bc947261bb0bf787a7c16aa0aa377e89ff5c15d615dd1c0e6d0c618024ff52baf83524129217070684821ec2e820c47051087de3d0631f550b996a0c6193209c4e418d70d418018831865182e542ff1b0318bd68a9e3a0630c010b738779c10f60b7b0b03835ec1a920949047888ecbdfa32763041a6bf46169208350fe982ba415aa15bd0aee85ccbcfa317f30605912043fe60a0b6c506ef462e92168d45e8b4f443c52ca510f4762f462e921629652887c3ba7a3b51151e864f463f5a3ec13c0368f47fba25607054760f46cf6e0800fee8c2334d1be1fad75a8b374593a21e0ee6e8c2d256da21f4956b06d7463cca1de5060a87f94161e160f068790dadc3a21e0f2f1f9b1cc3f5ac9d1bc03824341446e4112405821441a61e1d1e670be584151e1ed90436991ccf622090ecf68cc5d46e9afd2155a88285414dad6d0db68ef5441069d6d1f3a8823341546334105ed85f6c2be60bf30b0d82c6c2e9a94d10bb8835242c0e09070683821ec3cf6097b0fdd8369c18ce16e705fd87a9d41a2f4e11df0b1484106a176506b290d8b29a3f4e10bb8835242c0e1e0704838341c10f60a7b0f3d825ec3f7616e70fbd82fec3d4ea0d11df0afd4341a30c010fde859d43cea7632dfa8f148410020c0121b59886c3d02e6110690822642e821f911b0a79d47b6a2099f0bb8835243f5a81e178f076d462ca29b518bb88efebd6a308cd43286ad4618021fbd068c82c642e321f19057e82854106ac1517aa885b3d7aa30aa319a085b74d5be0bdb0bedb4c442b79f5518436859450aa20b8f0698825e461fa0bfac2a8c5d24106a0d311dfd857ec2ff62d4b0534821ec12f6164f0f8b8229c2d2a17651fde705462ee20d490483879ec17f6ce510b67ab94610da7fcae728c233567c18e51e5288255c136e1f4f0ee7be9442d9e0a6d4328e68452c21fa518436877d534a1da518b0487e9334a30a157528c24352a22164ce528c30042e92e4510f20828442c2209110fd6828c42bf60bfb043d879ec18ce16e70b539bc643f7a090d0b26822b41a062250f228c30042e929f9106a0832c415620b290b94829242c0e0d07043d825ec2dce1ea73b66b6785c2c1a0518fde9f1b46ee20d4d1ea08d97c17a59f918ba4820cd9922175d0fae8237419ba1f9f0f99832cd2b220a5f0436828555721bb918b73821ec2f4e081733376ae463f7a0b630efaba40411e28d914ec8821ec194e17a7040b82d34185a090305d16764618021fbb05b38f3d42e818d919f3c879443bf6283d05166564618021fad7d4887994102a17e50af287cbc13de0a1f21b5b33843f5e090d7788afa45dd2217410f6887cb41262fe9195388319b7d230c013f408a6341a99ee918fde82d8c3f760c7b043d829ec2bf60a670b0b8e9e42e5a0a4306b17ea461802d2911f609f1b42dce1de70478821ec16f626c12ea874a4764c20c00c948c581c1a0e087b04bd87eec2dce1ea728397724698e62777332f8c57b59231ed10f96732479e220b1f050a87eb5d12209490b038341c10f6097b0fdd85b9c3d4e3ec131037a2461a12090d4448722467d823d40c448c30050122087b0fdd85d0411e2080d1cfb8352301230c010653a7b841a9a35e50ba07bc4610a2080d6a8873c46180217490fdead4442cea1e7506ba87eb42c9a0ca70b53821ec3cf6170705b382fec12620aa90af4acc463c12161ce988c57cc17e6310d0b0d82c6c2b760b950ba688e0bba2317490afd82fec10f61e7b0b838241c7599b5118486b6443aa23465f0698654462e920ca70f53821ec12f6170706838eb33b2230a1539c56644610021e811a188778392231749065385a9c3d4e22cd043d879ec12f6394d0b8382fec1a0e0a31193a82aa3dc230c010b038341c10f6097b0fdd87a9c4bb996118466bd383cc23080105ed87f6c2be61ff304f9824ace4019a11860087ef5bfc20c8f065b8283c3f5a090d56088340c2c9a0ca70b539c45410f61e7b0fdd82fecfc65ac11f208820342c9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc670fe6822b386530c010fde9c4559a5216750f3a859342da61e4ce694c5d2493e60aa906b485745225209310afd821ec3f761f870b7385e752851992985a587d2c2be61ff30b1585fcc61062b0d36d9644a6169208350f6cbbcc43d2a09950fe494f043e9615f30ff9858ac2fe62b0d063c6d8a6108a16450f31826e3cc530c010fdeb60a5d45216750f3a9c4542f3a164cf514ec8a42f3ab82963e495fac175db229c11482ebce22a5f3527f585e74a0e58229841a83655de62179d388abd0a410f615fb1240a8303e8531fbb0fc385b9d28535ff3283983434161a096f04dca3e23705357eb0b77760a63fde081f388a97cd47d823474c414c5d24105216a906ceabb257192ffc90ff795fac103dffc9dae4834c42bf60bfb043d879ec3f7616e70b53a9f258f920daf283982ebb4f930aef7ae471f26100208350b4a832655be2c3c94c64a3ac42c561e2b64e4857cc17e61f0b05858a8c411a1c3c9958682b8413e617f30af987fcc1a1608ab0b95836446129f5c9a83985bbb6b930c010b2887e44175e16ef04cfab7c412de1dd11d3c9a02c2bf60b0d18c6727261692162b0695857cc10160b4b04e58252c3f9294c905f882af43f11dec986d782bbd5be21e6ed764fcb258d92ae51049882ebc103e16ef0ee8a9b275be2096ee364c7ef43bf60bfb053d879ec2f0e16a70fac8288c19060b4cf964c294418021fbd0698857ec3bf60bfb043d829ec3cf616e70bc387d1c2d4e2c150b81833642f021e211e4f65326106a175505f885ba389930cd904fe87884efd5b8c98528892c41a6198c9863c829e419325632e464c30043f7a0b41068c82c642e321f190b5b85d3c199e15cf0be78310415fa1efd0bceb3d270512083579a48799419ca176506b28283c2c9e094f6144b6a253512087b0b038785c12926d5145247cd262e920bd171248283c142ae94946a4820a42d52ce490fc7a7b443d5a16cf2d0dab9431a93c5494df8a39443f5a1ead388a979042d9dc5498fc7b7445329216cf0f5699d4b329317ad173c7a5264eaa0b4b0fa58332c2be61ff3050582f6c3eb61ebb772487e3cd076be498f56b22c473d99e49d624aa7c3dc93334127ed85b3b9c9308330528b51242caa1eb5050285d1c3e8e087b053d87c5c122e17d305e9823cc42b9aa49865a82e55c3118a498ba4820cdbe6216091d59649263db2be88f124c20d43fd290610f5685b3d88924fdaee24c2274f7d6a98967c46b1262e9217472611821ec2ba22852ea24c5954a2261747196387d1b889317490b5a826d43fca1de50b278253d83621f8f0f28828142e8e1f4705639308c10f60a7b05bd857442e0e1dfb05538219cd3660aa8e7c4e7625ef118f89b2bda0623ef13080163c48ac3461060c79054c8bc2b8f1308350bde87f4c13e617f30605857cc3fe60a0b0675826ec15760cdb065a833542e661edd06518238c10e60863186167626106a17bd0fe982e55c3121fb91841857642fe60c0b0ff98282c15760cdb0b9987df418c61f233ef56a6262c560d2b0af98202c13e60b4b04a590fabc313169904fc8d35411c581898ba485c1c7ee1be8985a585d2c3e9615f305f987fcc2c56166b0bf982eac2e8a0801063c8b3cc194a270f0b90a6443b5130ab5454466a262e9217070513b694415518a898ba482754b3460aa9068985c1cc2821624e144c2dc57bc182898536820d417a2b7090ff482cd43e6a2755050782d2c3e9608cb050a857cc3fe6080b0b15822ac3f5617f305d587cad3e1287094444c200419321fb91fd9829e43d020cc10460aa0c42bf21f450f6c833e33e131f8f33a987ab42d9e1df5048692a536e13083572f88283c142abb090bb2a1c262c9e1f1365046ec26106a17bd688487e3ccea616ad0f5685b3c7cf2cdf10f28857ec49620a95055a821542caa087b0ae88593c6bfe0a27535887815b4a20c4f06918253c16aa1ed9065a833ac3dd631950af98202c13320b5b041d87df410c608e2e884c7be537e2fe090b6787ab59ca28e50ff04c21b564120ab5430487c4c1226abf17338877ec17f60a7b0f3d8249c120e2fb504aa61826106aca090b27b08257d620b5530158253b94130cf106a48c08c1249b209f804835558412164f0f89aefc384130801041a87f4c19321695065a833ac15d616eb0af982fcc3fe609f30655821ac2c76092b053c8fecc3d020cc1046087f143ff209b30f918204be01390096638b3fc4129d9009856985ed4164e1f270453821ec3cf6097b0b838241c2ff620c0e7f8eefc42c9eadf10627b9fc4d796e670f3f8c234c2f6a0b27043d85b1da6e1bbf18b12833c450459bf184d68dd34b835abf18ba487c4c2ea6164f56f88253c10ca0a270b13821ec14f616070f83825241a92160912506b7c7d5620834e6f8c7e3ccea61e510b568281536a235fef2f8c20d415129061067285ab43d5a16cf0efaab6c593e1a9f18f288281393e3d4710fc7a4dc410f617070b638289c1a4e0a170f8b8ddc5d6e2a0f104a7b9bc42f6ac1b10b938593c14f61f130fe385893cde30835041983555e5e2e8f10f898244c2c9e16b30b4a82f55de620c4ef978c20d4106608f30b5987f74121a84f10ee88f144148a16510bd190a4c3bf60a7b0fe387e9d4ce2092d065a8348c3dd625e90471613c62e920b630fea8358c105260c4f478daf2c2ba60917068b829ec3cf61fc70f93a99c5c2e1a0f18ba4820d41066cc7104ea85754155216b3041e8244c10a66bcb0ae98245c1a2e5fcb053d879ec2c9e1fc70f9385a55c2e19b718fee827b3d6e30a95055ab4dc4189eef3149988253ba6e31dd1042264dc6106615fb0be38789c164e17a7040b8785d4ce2e17106da82ad552e2094f7798b06c4189e164f0ee8821143e260a550f638574c14f60897107e6a5c7e2e21e310ae8ae9c3e2e316511f9187c4c12260954f0b8c20d4f5f2164f064cb99c5de62094f463883554196a0ceb0b75857cc3fe609f304958c20bcce3b0310627699c6106a0a950b4a9ebe42c9dba718ba482d8c10a682714998b31c42c4e) (ReplayFast.packedGroup 6 0x161b05ad822ec3b760b0b05c582c6c2b761e4b041db6d643d02d5590b999f35ceede080105a4820d43f920ad50ef885ba4164217511ff387d949ec1db59840082d242f7a1fd346ac85cccf9ae67470fe4a91643efa1dfd0bfe8338c18c6174d4b5087734c4361ec13c87821231ab315dd045185d347a85d559841a85ef42bba08a33c7887df42ffa0bfd1c8e85f3572d2179504c872566ca8216dd1fc98296c2cb6cc410af982fcc1696161b0f8d82d6c11761dbb058582c6c153615bb4b2c821c419ea3b74cb2cc2d242f7a1fd3452c85cccf9ae67470fe4a91643efa1dfd0bfeb946314b308350bde8228cf1e21f7d434c85ff42f2a0b951f997f1662f3a8858de2cc5d25cad29f91041485aa53da1cc5986538269c10f60b7b0fdd85b9c128e2fd2d22cee1641069c459841a85f14a77e1fc4dc2cc2b548921d8598675827ac2be60a0b06ad8993310b36c1b402c7c166194e1ea7043d825ec3e2e0b171bb8becc300b30c010fdeae8c447a6cf990bbc82034f2f5cf99860087ef5746223d30fbc85de48e4a170d06308e4b30f330b490feb833dc3f91db998b7ba4e6337330b574c408315b57331fd30bee85ccc51d60d9ad9ccc7c4c1b3a82e8c9cceda64191de399860085d243d620cb7042e9f0f412eddd99860aa96633b330c010fde834641632171904ab826dc3b9e1f8f4a4c8313b4b332ff34ccc7166618021fbd068c82c642e329698ccccc77442e9265eb2af5830c4155208510eeabfa64188e4111043d8258d2501fe9986008c48c654608230b118779cbace0b7b0b1c975436d330c370fcfbec632d331dcf0fc785b3dd9320c4ec34cc7b74fa21fa99860087ef43cea097506ba830dc3f3e851906477ca66106a1fe913aa832dc3e960ccb050a87fcc14161f5b0f5d9d72df901ec998ee8a9ac35933fb1906477326610020b490b9887cc42f1208b6ca4cc25e5c9330c470523821ec14f681890fa385954a2259899860085d24142216110f0887d5c19ae0c310afd877ec10f60a7b0b6385b9c3e8e3be11a3e85ad4136a08450b3c82813ee3308010560823042bf197198f558216c3bb674e106428298bf6330c01041a87ef43f6a16750f3a825d41aea1fd7067b8233d0a32094506a282d143cde0daf069782054173a8d194a88ae4639a3308130fe2634662ee20d490483879ec17f655eaf28cc5d341399a519852d87d2d02d18519850a82175b231b919849182533b2330833770c85ab43d5a099f0b26ba944194e0aa70b28821ec14f60b670f8b87e9dd5d216b3051e828b3dc33b619046191c939c3315f1044985b641349b619c80c8267d243227551cf682d2c3e960ccb11aa85e8c2be61ff30505836bc17b61f5b0f5db20642dc59219ea0c820cd6dd217070f838321c10f60a7b05bd8599c2ece0a97757485acc12269b70ea0cc296c12b631750af98202c1b5e0b5b045d820ec2dc60ae30bd1b2066eb961e6f0ee885eb541629948c80cc2334d1bebe69041a87f4c1066b6e90b8387c1c190e087b053d82dec2c0e1667067385d9c152e094906a49a0ac2be20cf10bb887fbc15de096550f4a37a414e61f550b598244c13da0add0ade835cc15c60bdb041d857cc1016310d0f758edcb1bd308350bde87f4c2e6623ab045d832ec2be60bf305ed859ac10b616e3057185c8c3efa1f8305c182694791e17551e16856f343d308350fe9822f418661eb3045185774132a163d0b718ab0c3bc609ecdb74c20cd85d216070f03821ec14f60b670f8b8799d95d216b37574c2cf41b260a1ce574c5d24122609ed056e830f42b7a0aa90f1eacc4385d33ca10ba460ba610a64a39195188a8c2dce1ef322116b3a614ee16955418633a619e21f131479988aba9d3e4e90544b8da3c9d3e569483082cc43f2e16b705bb833dc3beef7690551830043f5a91611f6085b9c3bce087b05bd857ec194e0d7b04868593416ea080d43b085d041a22d660fbb4feda42f6db76985258792c2be61ff305ad822ec3fb6e8a0fdb4c7eb522c23ec10b738279c3bce087b0f3d82dec2bf6088706bdad683c6d3b56951b4c29b42e92cd69059885adc16ee0cf70efb82855b921cd69c728858a43c528650dab4c5d243f2e0a294728795a618ae08b7065b8283c191ebbd0dcb4d77bc1069d969c1e8831e332d30c0106a4885342c0e0d070bfa821ec12f61fbb0f5385d04161a0d4cc0b4c2ef4a3d61dbcdf34eb9a44ea9de69841a83514168a1fced734c2d2c3e960ccb0af987fcc14160bdb0fad87aed7c91c6698b4c87c8c3f7208e30582877e334d3165d14797a9a62f7a0863044285c143efa16990efc893e43f71e2698b9987df418c61f2304717f1a6106a162b067582f6d54921fb8d634c20cc3d660ca30b598238c172617a30579791a62f3ad3d0d234c79748115c469841a87f4c1932adf177e8833e43eaa4ce70b99721a62d6a09b50ff287794142af7a90647bbea5d3820a8ec034c30043f7a0905050287a8d8991efa98f56a3ea418bab5d0c7d4f9f44b835f7a9c83085ab43d5ab0a943d487fbdb752081ec3d4f2ea415de16ef6dd4f22a42df20af95f549c0c3975399295ed482be41a8e087b0afdbf6a449023a79536482ebbfb533a796f646f6a618021fbd0f7cb3aa41ad281a90b3a825d4148216fd04cf879441a6217490419857ec3bf6087b053d85c1c1a8e1f170fd382aa42df20a2d0ee8828f47eee09630b59606a7dd520d315f54c57ec10f616e749e87baa67e3a085120f973aa6169208350fe482ec43d2ad2a96a5487a64133237c5063c8c9e42c561e2b0faa857cc17e629cd058585b2cc845d2a9841a87f4c561a0ae104f985fcc2be61ff3068582b2c19d60abb05c8821a4196a0bdd7418752a6106a0a790f15824ac1a560bf30ff98202c10d616eb04a59f0241389c8a986a3821ec2bf62480d854e20a5cc521ef90fdeafca586520aef779485bbb7e531fbd0ff78207dde531e514f24ab124120a0d230b8185d243f7a711524f997cd4a8e6994905548fb0413fa0b1d0afd857441a1a7deb043d879342f46)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff30461a22c42d8615c3104a8342c1b160a4b0b15835ac19d60d9b05ed8322c3b96172b055d85eec113a175b066d99d1c17e60a0b0fe4830ac1a760c0b61fc8ac35d60a0cb557e882354813e0cf9453c7ac16106a0b9530388d45c127a15bcd982c5ef414fab9050677a8c1722c23ec10b738579c10f6097b05c385f1c3c2e0bc70f899288c180222a3042982954198a16250f12828844641b905841a85a541932a3f948b08fb0414dab6055882c20d43fa65a4f6a028296c12b60d5b0af98202c141608bb041d827ac2dc60cb50651923ab6c0b08356e02857cc16960b2b06d5822ed780a17db0fed820ec17e61ff30405832ac10d6163b049587bac14f20cb504c48f95419464770de02ccd05a371dc058b1587eac17b60a3b053c85b8c13120ca3668c75016106a1fd329de9693c177a1dbd0fdc93304e24e0d730af985ccc11560ceb06cd82f6c2d760cb50b718202c110a42c10f958c2537ff381f967fc8223ddff31e5d57fcc963dbc61cff9d0fcb27e53bf2a7f9045b91c454bf2f5f8d3fcf2fe42f3adbf9042ba97e415addbf993aaa8fe46e9a8df93f5972fe6106a1695064ca0fe44eaa179d56fca8fe611869160e1fcc9834716983f9840082d243fc20c110afc677e61156f1f906556b7e66e9a7b5346fcc983578b1f5f9840082d24106a17310458ab3a34bf376d13fae8fb042dce09e7043d879ec2c0e08873228727e63f56086b78fcc57cc17e60b5b045d85f6c5fa9a1f98fa59c67c46a981f9840082d24106a1fd30f0a83454162a15d706bb8787c1592170f0f2ea53e410326f5d14f287dbc2d060c99617c8825416b615f30685822ac3f561df90afcaa0c415463fd0e17cc5ef5d7b22e510b8f87c8c10da92910fbe8352416b609b10af987ead506194f993a1833ac15d61eeb0af982fcc10160b5b0655820ec412a42bb7b8c82b8c6682db390b8f8dbc410da64731b3c603e6106a1f350672835942ecacb796dbca5de50ef21def0b87bc6043edd9779b3888215c3dae44dd056b61de7c8d208c30bcea4583b6f308b7053b879dc8e2244dce5bcc223c19def1810bf76cde71af2837972348223c19de1e5d4a9c60de6116e0a772388a54e3baf316ad0f56836b5f4f2e9c1051b635e6ce2208574a9c82b5baaf308350fe9b25e416b6175b0fad857cc17e61ff3045587aac15768f38e4bcc20d43fa62095573c830d419aa9e79065187c8c2e663517065d888651a719e798bfc89945df71ae798bdea94e43efab5390455832ac2be60bf3045d82bac2fb6b078fd3cef1e524f1ba79867585bac2be61ff305ad88255ca718a7986519dc442ff20a9906c8649e618bab738f13cc218c2bb2d96904c2609e618baf0591a3a6f1e611863ec10b7387b9c13ce1de7043d829ec3cf60b7b0afd82e5c110e0c9706bd8ddc530f25f350567661e78d72d1b9443c97cd42e3d8879c03c97cd43dedb079841a85ef43fa60cb5529c82e55c4d18079dfdc97cd4151dbfb9841a87fa419ca8fb8f7dcfa9a411c5afb9841a85d559d518fb9dad0b9ee4163a089d0486a8cc3cf73e5390ff987d2c2dd61e5b0fed82aed57725f3505d76aee74b72f9b9041ab7125c7720cb506aabb6e3c7730b49041a87f4c172a0d950b9987f24127abb30f6dcc2d24106a1fd3046a833543f92173305eeae4e558d1a5b9c2dcb20c4103d85b9dcdcbe6e79062a0c0dcdcc2d24106a1fd36e24bbcc416aa0b9506ca8d8357261d1b9af9a87a7b23730b49041a87f4c1aba0b5d0f1b857dc3d9e0d9f0f2f85cbc168acab91f6085b9c10f60ca7435c85a3d8d731e5d121561ae6106a1fe9755c931bc4ab23aa0f55cc7ab5e3b20c5ee55cc20d5b17288b90b5687ab418beecb90b4787fa579720b1d5b9c6f2e74e7209bd128a88253d9730c010f2ea0ce5fa7264734948a65a42ca20ca704a4835c41462087b06d08bc8bb1730835067285d942d1e58eb0f77622e6106ae0b90ff485a3d21731e5d6f18782e675420a5b0af9931bd48d2168edf9cc20d42d2a8888cf9cc2ee4182a09233afbbf1631e73289d441885ccb6e73f05936b775ce63f7a0b635dc8827f34e7308350ff4b94e4642a09bcdd9cc90741001db3986d699bab3673c6690fbe7ace616b61f5b066d857cc3fe60a0b054587d2c1816213ed19cdf5ad2942260cc19cf2445fa730d4d1ea0a7b63ba73323f04d7674e63fa6173305b9835cc7add8d398431857642d09b5398b4c87c8c17f195398bf299143ca7317f32b75694e62bb208631a0abf1a3f2731dd15b146e4e63c7a09bcec9cc7ef411720a610b7d87bec3cf6097b04e387d9c3c8a1e43048e684e6106a1f35045ab3f644ea9be398b73821ec194ef1d8f71cc2d2c14d630b2e71cc296c2cb61e5b04ad8356c2be60bf30ff98202c14161f0b05a585aac14d6161b0aed824ec11760b0b0655821ac163609db04858792c2e76083b681c6f0e7a962f1d8ee1cc296c2cb61e5b06ad857cc17e61ff3050587c2c169616ab05358586c2bb6093b045d82c2c1956086b058d8276c12161e4b0b9db40e613d66cd6c81cc230dfc61e039845d832ec2be60bf3052d87aac10b61dbd1e47a5c641509cfd985a587d2c199615f30ff98282c17b60b3b0fad87aed1bb1fbd98bd996f8517b20ca317287af6615462e50d5ecc88743fa5cbd9ceec820d317b39cc10bc77cf66106a1fd3063192f5c2e660bbd0ede832ec785a0bf3046aa5c633bb3169513dc7b766485632a31b56ad0c31bb317bd0fe991aec44c20b536cec85ccc192616730fbe8200c11c5d9d98bde87f4c17c609b30fbe82e0c11c5f1d98efa8267459ddd1d986238591c10f61e7b0fdd85c1c17f6c830df6cc30054db21fbccf6cc7ef41a1a0b0d04feadb64702a16e6db6cc30043f7a17f505fa8b4c34db35f3527f5963d5d5b217790bfa82fd447d1ead9860087ef4be6a4feb2c7a87de5a9621e4d068682c347259c2d986538269c10f60b7b0fdd85b9c128e5fead66cc200416921fd3052d8596c3cb6095b6620857cc17e61ff30405827cc3e160b4b04e5820ac14d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17490419a8b9535ca1715064a87ddc3c5e1eaf053783055edcb0c0104918d8f4fbce31230b688311c10f61fbb0ba0821645fe19ae5e9728305412469f390fdb831dc68fa3a78e972c2edc3e5eece4f172c790545cb989905ab70b9619620ab105db87974e9be0c48ce72e7ce5d9cb168d5672c294d89c9cce5abdeb93942f3abc594b808233546d1e4e5cca28bd35e881c4e5dbe2879942d6a09b50ff2828543bcaa0a4d472c230ddc61c8e58400820d42f7a1681060c828642c321e19048c8795c156e1eb705a78233c139e1e010b80859f41afae76505a2a7ce41b1de765d33282c753e720d8f041a8294deaca0c0f044e82a7419caa0455be28230c3fca1de533a38293c3c9eee390af9858ac3f560a3b300382624178a264304097d59615120a156fa282d24106a1fd30b8e82f0d19d20a4f0bb287ee42c561e2b0495857cc17e61ff305a5822ec1716086b05cd858ec3cb61fdb0b7182b8dacca1f490f4a9a9f42b8a09b34e9c7599616921fc90f38953f34ccb8ca506c783055d4cab2650607a699610baedd8f532c20d4128a0d450427a96642f1db265841a82f45f8ca1f6505b28293d67321e4efe32fe6941b3a29636032a3194d336b86505276319611865a4f671c87f4c3b7a0bbd06b98e63d5732f3d955ec6e196106a522f251c8ad8c47a6178f0f278bf4ddc72084f0af982d5419d6efd0e032c2d24106a1fd30fa485aa5b74a0a4f05d887a54138a1fab0435857cc17e60aeb0b2d832d43b7a0bbd0bb98a733b74b174934cd87c4c654682e90b738279c2bce22a3043d879ec12f61ef3052a827ec2bf617c705938221c178e17b505548331413d21e252818824c418621ef10bd682543f34b65413de0b6165154a08c357528296c2cb61e5b0af982fcc3fe61f0b0b55829ac2c3608bb0585832ac1636090b2dab6ba96106a264d115a8fe4c2be60acf0685822ac51c217ad68ec93facbe6a65eb2ff585e3c149e1695284862a963fa653bd057185b8d794adc3926a0876f41ae6e03955ec6f297f7b21fd2ee52c5ab43d5a0acf325a830557db18ca5841a82ee4168ac4a50b5687ab553820acee252c20d5214a0c0f4452879941aca17650f27a69a4149d88a5c7428770c142a0bc35be264296106a0ce5574268296106ab7250b478583c7c46170f045b8223c10ae0b454792c2f459d0ac868db92c2d24106a1fd36592b0c941aba0b5d0f1b857dc1b3e1e5f0b9782d157971cb25841a8575c1aee1e1f054f858bc168aba7913a170c96106ab5250b9b822bc168a9d258bceb34959d0a7f6ce692c5ab43d5a57eb0b2f6d49610020b49041abb89419021fe106088355c15ae0b450bcebc4942d5a1ead2bf5828dbe24be1250bab9b1cdfc4a0a36f092c20d42d2a0c994efc857e3fc4bde250461b14c3bc4bcbd94f12feda42eadee25841aa5894128a0b45041785e743f5a64b2cb12c2f441002ac250540836dc14eecc990f3b85e741496164b0f25857cc17e61ff3059582d6c11760cab0b75b11a4412a17b7363987bdc3d5ab768d612e3094125e9fc4c612fa095d50a179d6c127509616b61f5b0af987fcc11560ceb0b9582aed88d1d825fbd48230cf23de825867785e75404a90390536820d43f5a78077db4bff13404b16ad0f5695fac3d3dffc584d785a541932b104cfe2c31759f8aa3f9609073f163d5a791f27cf82cbb6f8b91b94c62824bc1b1e0d5706db858bc115e179d041aaaf143fd2e4c4d5e2c20d5f18aa4c504a2b79a4105e6c73060085d241066eec51f6085b9c3dce09e70ef3821ec14f61e7b05bd857ec150e0b2706c38221c192e0d7b1bb8b47142e8216d1103e82aa43baa17090bda9a46c4c95d1c58ba4820cc10a20c3104e88a13c155216b30b2a82bc474fdeec5860087ef447a6c0b1782c9b06d458a09810f8685b448e4a0c310ffa8294413fa57816062822e43baa17096c9c9375c15da087b0f0b9288b458b0c010fde85d04101a085104a6830c42e1a09d104feb0314ae160af1043d85deddac1e4c5d7fc8583b498baff90b07a8fe520c1f8c58b5687ab4afd60b2ecc62c20d4168adf450b9ba43142d5a1ead54e08597b218b179d4062a8fe4fed9c0c5c09885d23018b08350ff4abfe4131ddf45841ab75e50f0aec4565a287fa5ae8aeff90b8775d1618baa74557fc8215b4e8b874520458223b0e8b9b457aa289d54933ebe68cda2d78fcb4befd450bdb72d1610020b4960a2aa5156a8a0a810ee485edc2f3abd457ea2db1cc3dedbd458466b65156ed2d4e96e48822dc13c2387afaa2ebfe4116db545caa2a95142ead9545e2a2826bd4a8b179d7db4715170ef2ea85483082c75b28b08c3351c665174672eb39104a6a5162bae0d770f0f89d0c19d615f3263785c3c3f3a408ae0a2c20d419ca0d650bb2b2de52ef2db797b2285c3d108a1f6efb22fa91411863ec10b738279c3bce087b0f3d82dec2c0e088706bdacde3d48b9c4505e8a42e43c1e179d72b485b0c2b862095363982d6c3eb60a8f0af987fcd4a319c45858ea4583d88b0801041a85ef42d020a190b0c8246414ae0ab706a7878042e02167d67c2bc11419ca176506078293d108b1e5d52fc7c1179b0a0a8950228230c18ba9160d022c2d2486d61fb94742826242c561e2b0495822759309cf85841a87fa410321f3513aa82d2c2be6160b0b158f10b0f0b0801041a85ef43df2f6850b40828642c320919052b82adc1a9e167d56c285fa410320b3513aa82d2c2be60d0b0455942435b0b8d8566c2fbfe4181d8d8585a4820d415120ce50bcebba1522c208c321b587ee51d0a09890b15878ac1256c9858af982fcc3fe6c74105a5822ec10d60b9b0b1d8796c3fb61fc90b71953f415c5ee85844eaba171d0ace8584619101b1d0b53bd0fdc7da16106a80f95ffc82a243fd29a850aeb835dc3c3e2743114a931bb350b179d55427aa1711629060d542c2005a50a0a8164fca8c15ebf1d285840082d25590a0c810ff0820441822d579046ba4584aaf63ec0d642c2d24106ab3051a1aa87e53bf24c6f250fa41842be6) (ReplayFast.packedGroup 6 0xaab0bb585bac3c36171b0bcd8796c3fb60abb0bdd8362c1496162b33a382fcc14161fc90615834ec18162b0d05e8bbad4813e1f1f0436991cd976a3e790f5772ed7d60a8a790651919bc19f1d3b585a485a35f56aea85250f931bd20c22095058e822743fe615f304618336c3e9616eb0f0d85c6c3cb60abb06c58292cce8e0a0b0fe48302c561a0bd1775aa06d43b9e16cf27ed87f943bca164f370f8253b036b174904199de7c2eba0b3722bb7bad61692083557e8832d4e65e15bd049e87da4a8520d8904caa356412e1fab58fda820dc15ee0ccf05cfbc4d4163a8a34c55ac5a35856a1fb5041b82bdc199e0d1f489a70ad7e16aa735058ea52d4171e0b5705db87cbc1a5e4cbb0461beda5bcd29060ca5ac3055896a1dcf7ad0712d6180217490491ba2d41a821729351c7a2d6ebee663b4f9c9d7ddf669f0b58beb87ddc3e9e0b1f0f178305412468735058eafcd61802090d0fd69bc64901609a705bd8251c1a62be91041087de3ce6b9ac10ba469cd7966a8de5640a61cd71bcacc94fd9ac30043f7a16750f3a8248c8e49ab35852bb2393966bc3350bf085e5c3fae0937519aa7ce41aada33585dcab393866b0b49041ab84d417720b4548aabc4d5326a1ec9045b8339599320a4b0f25857cc3fe61f9b05ad8796c3fb6209529ba664d7d50a0a53062b832dc3d1ec4e4f89ac20dc15ee0b9f4e72644d73e72092ef09ae379522aabe3505ab830559729be35e97283054124675f731526b8d6106a1fe9045a8215c191e0c0f0b8785a3c141ef834e31ac273d34698635ba6f8820bf46b1ff3250f6e8d62d1a50f55be2668d63c0217010b3e835f5cec98a35cc6287f943bca0cef0bf79581c3d3ea3f9041a8c3ad386a1695421a670d6106a1fd3621a82f6c107615f30405822ec3dd617330faa832d3886b3341421afeda4135df8358400820d42f7a0be90bf487fa410320b350f9abe75410ea0c75053a820dc11ee0af7068f82e7c12021f01053e8223c4eaa34010fa5857cc3fe60d0b06c587eac10360d1b05ed828ec17560a53050aa2f5534ca092ec5eac2ee57baa98c50f4faa394131a354119a085af5767215ccdeeac294c142a98c55472826342dc60b1d0b8e879c519d2dd3906778328c19320813622c7e7562e92083375aa82ee54daab4d50f8a8325416ee275505a587d2c1996a1f90af987fcc14161eaf05ed87d6c3d7620955f348e7b4b1be1f1f0bd1829bc3ba26dcad36ac5d241066175d066e877dc4eaa0b4b0fa58332d43f215f30ff98282c3f5e0bdb0fad87aec412abe690b719637c14be0d2306b785eb43ca21e2d14479c0c369ab0c010ba4b1d544eaa0b4b0fa58332d43f215f30ff98282c17b61f5b0f5d882557cd239ed0b719637c2f460d234baa828442c221e11066b87d5c74f215fb0efd821ec14f616c70fa38ff332eabf29944aa83174bc7dc755859887e5c116e0a53050a85a353189eb55e9aa82cc43f2e0b770efb943d41b6dd35593aaa35542fae1f770f1787c3c102a9d550461ae2533aabbe6911aa87c7d06021eaec6aae5554166e17f76aaae7ce43e5d95558b46bc5541802174905298285585ca839544aaaf9a41186fc595be2625562f3a5a5ef8aac315c196e50f50b0764556180208350fde87ed42cea1e75061b833dc2dee0b1f0fcfb89543fd2db98fb2ad5c441246b91932688329c3d4e09a7043d825ec16f61f17068382c5c128e377106a485f4c3ef209b10ef19b023c4abc795058eade5417729c55462abb154133d9c55854eab263d8ab086d564ca515410698c55841aa3e543f5aac994a2ac2a2520c24a1f0672931bc118620950ae199d1c3fe615f3052685d6c19b653450fa585bac14960bf3050587f943bca87990b358302c15de1fef158694ec31f2b0bc34a509706b6f2b97950544b6e632f2b0c8f48308230cf575c7958529bf65417729b954830b6e63372b08c34f9c87e7cfef5cb95860085d243c820a110b08822a487aa099d605892ea3072b1e5d4dcc7f657ad2a08c35b4abaa14412a16c30ae182d6c3eb66a910af987fcc3c7a08ab06758296c3e96172b055d82ef42f3a8169056eac654dd5eee94d8cac30042e92083506a085ca4196e50c3050a9f245c732176562347ba5618021fbd7b4a859d5f531f695a2bba73936d2b168d534a75a562d1a90615d4aa9a5616ae0d2f05db87cbd89c9ba958ba495ef5c9caf29505148315c3cba8e50f94ae4a542deedc95064764a562e92fc950614832dc3cbae450fe4af72543d1ee468ee4ac5d243cbacce50f14b2943992b1749065485f5c3eee0b1f0b14b62543c5eea850f87879759921b8958f2eb7983b12b0bb9060a85a341246b9150544a41842f3afd150f8f82d24106a1fd3278c8329c134ecc59043d82dec14de1fbb0b738251d85b208ef3b8c9d29417de1eaf05aabbf442d2a0ceb04f5857cc1416674705a58356c3f921dbd05de824f4621a0add05d9991bbfa2bc9595f308329c134ecc59043d82dec14de1fbb0b738251c17a274a5566c87abc177a15dd35276e4563e1e1e5d5f0a82435a062d8155c8c87ef4101a1ff504fe85c342f260d4d430a821ed3429be158fdeb40c5842a080d0ffa827f42e1a1793430a821ed342a64f336b782bb4a8e186158b038785c1a921eed0ee96685618021fbd0fdd85b9c2e8209fd068482ce42f264dd706968e50b842bd031560aae464134e696f05bd8251c2ef1ac15860087ef43e1a170d04fe8796416261741770887eec1292087b060e8bdd3b02b09a734b782dec128e0b78e40ac30043f7a0d19058c8255c136e1f4f0ee7a0f950fca90610461835e4188e1e47043d825ec3e2e0b17060a8ddc42f3a3e7d0be991e14106587e585078205412f20c470b238791c10f61e7b04bd85c1c17f60d070fd687e744181a3e584918797558c183e585c7baa14141e0a53050ab232411861e5d39a263796180208350fde825141a8a0b4568f2834641632171904ab826dc3e9ee9e58ee78313c171e1f8f724c8305412f1d1e5a87da879323cb086d294a8793343cb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb12d8bdebf8b43bae0b4f068f85a7c412ae30cff16c3004106a1fbd781682d0418320d19058c85c643e32165704ab85adc136e174f06678573c3b9e17cf062082bf43dfa9b0d630687fa44eaa0a0f05a587d2c199615f30ff98282c17b61f5b0f5d82855485a16ad0f5ea84e4e622a3e505c7882559e91a42df41682e3d705a08c34c166e0b646aa58df4ecc660b6e622ec60f416c825543f2be692c6fb1663e05b0c010ba4a8b343c8217e10508858443c220911045487e5c3cae0bd7041b834dc3e6e1f814d868294db79af835793a8315c3cba1fad727a828c3b79b08350b5687ab42c6ebacd062b87fa5879a3ec10b73821ec2bf61630e1e6c20d5bb9a0b570672bc733bb9b1fbd060a858c42bf61dfb05fd88c0410f60a7b0f3d8319c2dce1fa70b2385de5539a09fd06868250c1159a9cd8fde82fd42e06162cf8e6c2d5d04f216b504da87f943bca1e310b6b8275c2bf61dfb05fd821ec14f61e7b0fc385b1c2dce17870fa385a9df2728069066bab7c43eadbacd8fde87974146215fb05fd9202c10f61e7b068685b9c2d4ec89104fe68b37f99a16f70fcfa8c33f99b84cd0b9b8203c12bef4cd041aa74943fd2b30cfa66c20d4128a0d4505a282dbc10dedd99045761336106ade8d546682d15361a0bf765866a336106a984d0b5687ab4135a0dad4ba6a3d35f09aff4d4fa687a3bfe9b083577a6832dd3e9b1fe96ba67bd36106ad74d0ff4ba9331e9b1797049bbcc34146dd74d8529a9d332e9b1eb704e7bb2334e9b0c010ba4ad93416620cb1055887ac42e521777057b832dc13eea3f5041a82edc19caf94d1586827cc2fe615f30ff9822ac19d6172b055d85e7579ea1fe50ef2859dc12eec4690fdbb93d47cf1f94d8bce877d4121ae14d6b5099e2c3f6e1fe50ef2ab9342cee8b0d04bb785367d8216e70f73821ec14f616670bb382fb42ea6091cd726c7f943bca16775c86825db6c9bc64d5326bcc34173efa4cd326c7a7df499c64d844fbcc342e3dfa4dcd26877dd149a1e8ecd26ea935d49bf30d05476a937149abc390f7b62936106a9f39462687cbc14be0ce50bceaf3d4c8e61fe52cb28e9e5329209ef06b7ab7c43f5d8c4de272ae8d4163a1e650b5a826d43fca1de56c12be313f09b095d05fbbcc3418bd984dd71a85a35f31a0bd15fc6878dc2bee0bf706cf8ea842d1e9f390f2dbe8d42e5dbf8d840082d25d71a0c810ff08304417921797049b8215d966a9f39058e85a741aaeba350ff282b5dc24a9e24f5c6c294d431ab38d047b8787dc319b38d841aa76341aee170f4f9c858bc98de0ce50af9833ac4e859d8de59a82c75ab1a1df72b0387bdd47f2e4e8eac6fc9d43d1ef1555d1aa7ce43cca8f24fcc6c20042f7a1681050c858643c320919052b82adc3d6e0d4f0f67b18d3c31bf275044768636166217970bbb82fdde4ea0cb6ef46c30042e920a896646832c4156217290bcb87adc2eee0bf74d86a0a342d5a1ead04fb828543cba0c490b038341c160e087b04bd82dec2dce1f170f5385c5d40a1828dfc1a8294c142a1e5d6f3abe433d91b1ead558682b3b991b0a53050a820d417a2ba3504ae824dc3bee09cf044f82e7d361a75f705dcaec342d5a1ead052f87974c8e63a796380be4341ade1e350f9a89d5416961f4b0465857cc3fe6080b0b15822ac3f5617f305d587d6c3e5620955f9ca4924c5c5bb0dfc1a87975f2199b0d841a822d5efe9ab0d8bd6bcc33961b9f390b9762c37a84a2094f986c3174afd5b30d84c78294c142aba34f186f89e53671a30d8600820d43f7a1fb50b3a879d43fae0cf704678247c2f3e085f4a8687fa55931950dfbfab89542d5a1ead5e1c8267bf21b0a155e7a6e436100208354c94976cc2c561e2b0495834ac2be60bf30ff98202c13e60b2b0535822ec195616eb04a5b11a59d52afb905f8832d41b121fb10b6287a043bb20ca4e306c30043f7a0c19068c82c642e32165704ab85adc136e174f06678773c15fae80d05c7a503414a6c8c90461b30343d5a16cf062e93f6b981bc815793a82c74141e1fad6558650363ccab80d640a82854141e169d69da6e0362d5a1ead5e1c85b3bd01b0c150ba4825e4188e1647043d879ec2e0e0bfb77fa85ab43d5a09310b67857455ca20aa8f7fac7eb414a6f27551f28283befeb0c01041a87ef4128a0d4505a2858d41a6a173545fa834641632171904ab826ddd3c98bf5860085d2507ea0d41069482edd47eb0c150bceb79d307eb9df505eb8247d3e72162ecefaed7d43cae08cf04e78363db94aab34dafac3005c5cab9f50feb824dc1aae08d76ecc85d5b73eb0a5348fa83054142afa7506db87f3c1a5e8ab50f56b590323eb0c010fdebf3d42cea1e75067b87e7c1a5e0daf0491a4794133e1ead46f2bc9d4163a0c8f5c8c8f70c194e1ea704d3bd95410f6097b05bd87eac3e2e0d07058b8251c2be6377104a485de414d6ce1905e97f3d7aaaaba34de7ac5d242d1a9b757dbab6dd42d5a1ead627a85ca413eea4f5413c793d6121a480ad27aef8e47d81c4f58ba4820cd6f8a175d0fae833743e660a5f3239830048aee1fc305118fb042dce1ee70ef3821ec14f60b7b0bd38299c1af697750f2883145ae7217410426ab2432eeb1631051687b456db1c77586009fa04d129fb7584ae82fdd2371db75d5baa2dd336eb0af705cfadf1356eb0a5706a7b239316eb17497eba82cc42e5217970bbbbc9d441062b8362ba7f5d62e9208355be2824dc3bee089f0f1487cbde4ea0b450f4782f453f2208c3553a715d62e921fbd041982cc42e5217970f5b85ddc17eef27510418581c160e087b05bd85b9c3e2e17171f6095944ca39de758ba482ee50cea0b31059485e5c3d6e177705fb8294d8ceaf2756d3a719d63d5ae734c33ac248d7e69fa75860a828542c1dda758ba485ca50c6a0bb6d53ac7eb45a42090d5f487c9d6169208350544a2ad417720b450672b4ed42fae1f770fa78347c163ecc957f989287c98de9061104a82c74113a1ff30af98230c2d8615c30bad8336c2e160c8b0fa58772c2e56) (ReplayFast.packedGroup 3 0xadf1053763ab7ce5a0bd10ba4bf8b4195216150eeb85f5c16ee1f7705a787d3c1a3e0b1f064f85a7d615aa2ad0f17b79d4163a0a536c4a68ab7fc5a84ad0f8787975fc5a16150eeb85f5c16ee1f7705a787d3c1a3e0b1f064f85a7d77a208c36f30612b7fc5a16150eeb82ddc169e0d1f064f85a7d20c21dc3793a6c2b7fc5a16ad0f5687c7d7e5afe2d0fa782c7d49e9bf2dff1685f5c3eee1f4f058f8d1d418ba64730653821ec3f76c774f396c20d5fc5a16150eeb85f5c16ee1f7705a787d3c163e0c9f0b4f82fa43fd208190f1a82cd43e6a27557c1a87c3c1696174b0fa585ab43d5a15f305f987fcc3e3e1e5d0b15822ac17b6088b0f5587d6cd8e664730f578e9e414deb12d0f178248ce721)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb0ad68f282a742d3ac2b4edd6c5d24106a08337f1685c54192a17d70fbb87d3c163eadad04a283514168a0a6f0f57878bc3e1e08157b726b6b6106afe2d475687995cb5a1fe9050a87c3bcb5bfe2d42d6830543c5d85adff16828543fca49650f87823bd095a16ad0f5687c7c2f3afe2d0beb87ddc169e1f4f068f82c7c2d3e64734ca48e9e43d5e) (ReplayFast.packedGroup 1 0x106afe2d0b0a8775c16ee0b4f0fa78347c193e169f56d6825141a8a0b45045ab6eb41512))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 2 (by decide)), (sz.scPropC 11 4 (by decide))⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 2 (by decide))⟩, ⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scIncC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 136, 145, 160, 176, 193, 201, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 160 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h128, h136, h145, h160, h176, h193, h201, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
