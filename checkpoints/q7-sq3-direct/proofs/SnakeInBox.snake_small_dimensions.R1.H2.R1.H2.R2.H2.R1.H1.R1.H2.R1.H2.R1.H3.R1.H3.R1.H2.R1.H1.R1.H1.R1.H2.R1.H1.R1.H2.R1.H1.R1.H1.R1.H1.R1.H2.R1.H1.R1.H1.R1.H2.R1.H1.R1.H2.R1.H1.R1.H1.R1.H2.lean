import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 48929945346069))) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (leaf 24741897609229) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 114912724033677) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 119311307415701))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (leaf 65427317923927)) (.fork (leaf 52232775720983) (.fork (leaf 65426915254343) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 1826911) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528306077785)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4260159)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4538783) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 98967723868206)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x4006e7121030099c07a203d401ea90f584fcab4cb04996e6ca233c127e0eab03ba01e190f100f17b88b5ccf43d003e681f3607d407d523eb8b9a04fca1f3f0b2ab2095c986e6521d601e8c0f5fb7ff5cc6476303b5d175f70a2b982877e078722ebc9f941e02b97c87fa0513db9fae5d23f191f9607e8b88b5c9c2e5b21928b88a3feeb95a07fc03ff01f88b8c00fd742ed01a40144f6c02b8905caa476fdc45ae5423edee22d72849f940a272dcda1fb90f348bb7b63105dc27e501fb00fdc0a27b67b07e407fd33f28175e3f6a17dedc442e4421828182c063203b701e280fc80fff2e2e81e619f940fda44470289ec9f572050ed4078503d481f800fc25c220ff15c7043ad03bac0f420f4607ab23d7cb760dc5d0289028980f1c8f3744cd81528088c49a0a23b04016e33a10580efc078c2e2e93f280f00d911ae475c5c07fd81f881f8c5c5d07973717d1655447eaf12888e1faf048cb86b04016e29a20a81d8c07702e2a33f28b0a01d96b87e3aba08028bef6e25215e015ee057c07cf01fa09f954edab86c5c4747e75c45ae22b3f283f74289edcdc1d600ec40769076d170da86bd70d51d8c077e07a301f800fc487e407e70289edbac2caac00c1005b7fcdbff2dd781005b84e882a025483b5d0edc07712c3322dd89f941d9613d45c2043f081fe10ff40ff729badbfd8200a2fbdb82a8af702be03e781f8c8fcb03f41407916554edab80adc0c47d781f601f6e5b6867e502898a67e1f42b8088632034813f28a54085b60513d737a7e55bfca7e5160040fd807ee0513db578513dbb08513dbfaa7e50fd6abc4a223c7ebd6ec0b7e45bf4431903b6c0f136eb2b6328c4eb7e307fab73f04016df72105add6c2fbd0ce2dbbe4305031ac18dc0cfa03b703fe90d204fca02a288eb51fb4d2de06d7a3e5d0d3006a908c716f4c16ec5ba90447828b8b798926d207f0576057716efc16ec52a0444796f100802d1a0437c2376c1c3c0e5604fb30ff480ec375d0dd807161a98944647b7416da95041990b7700ed7034813f280a8b69a20802869027e50151418ae5a3043b2a20aac09c3d6a8f7c1058129e078ab7430fca07ff16db03fe4100515d6534046ed837681c3c0e561a42c26fa7e5160043c041da80f0a07f847fb96e490ed2078403d401f800fc207f907fb13f2ad4341001b70e840c077381e880f5c4fca07a3b61401e36d919b6310bee6dbfa18001f9e5b8127e50fdb859508ee29b5c1001b6ea8409040b01d889f940764433201a40b51f6ba617dcdb6845ff03c3c1f945b6c0797b3f28b0a01fb29f9407ec6d8c22ede9e656d5d1dec07ce07cf16c65b6b6848c27e501f41b2240690062b81516d0fc1e499f9407d042ee577cada9a2ca8a1aa0c56b62f0400424cb6cf5102e0468023483bec100e080e077fb6c65b688077242ee12822b91c27a8b6808d2b036b23ad834e0351cb22968aab670857807dd364480d216a6eb62e8c4e2d8d81f70a9a4db2d4246027a80d20066402a2da2983ca22668475a869002a501b591b5e8d2b034c035ac0dcc04460517124fd200c85f203a623758bce56405b3416006b62d6c520d216a3e0d216b6e09520759b13506902d882233c0f096bf6b61a8eaa07755adb8338b6c290cf96bf6b5fa876903d401f840ff08ff727e503f59b522d83bb51f5a8f07972223ec96d6bc8b5d08ee703d101ea90f584fca07a3b61400cc85a8f1e370400420481d881dac8eda033213f28b51e50d76c280756ad7323beed6dd6b89b5b4dadb45d78786ad6da3bd80f0c8788078b93f28b0bf6b6a0cc96b620cc850d5020022fb9b562857802bc82bd80efc07ce03f001f890fc80fce04cd96ac916545ac345b58d1901e4ccbe702a53480ad59a2e7c0ba431074793335983e8e4be719448bec19a320ae7046722db87f70089f56d70b6e5f5b52150fb94fca2d4d96a910f140ffa47ed36aa0111e594d0f310b762561a16d839376a56b540078007eba3f5ad4b56a781e1d6a72b538894fb2095a8fb5290efe07e323f2c1f74da8fb23b5a8f982d1086b02b088f2c94164f879743fdcb2583f5a091805452d4221da40f5007e103fc21fe41fee0fd645d7d4dd85f7369a117fe076c07d783f281ffc05f902fe01ff10fd8da77462bda698aceac52c7f5a0db746dd234ac0d300d2a0352969a5689a85d105bb168c87f5c2ebe9e5d69910f4407aa6c820f47ad1981ff81dac0fab07e303f5d13d45a3651d6a1b591b5e86d9469581a601a6c0d3e06a3835ac0d8006e80354835a80dcc069a08c7169010868572345cf828b8b4828548054703dfdb34e1f2ab2df671ab47cda359f3b0f7f42a4028b8111e57236ab0965bc173f665ab2268b9f0447d78984f55a3085d591fd6b91d68a51d7c0762076f81d911337485610ecc64617de86716d0fa305c19ee07ee44cd82dd8111e597089f9099b2ce496184a9a48b9f2c89b665d189c541a036b236bd0db086d9469581a600d320d3606a3835ac1aee06c0037081ba00d5206e606bb01a68231c5a00051716786cff42a38175e3e3ab3940f8e47bd36731959c043423d883d9d772884ee02b00376c13ec8e9b070da40181bac0aef471781c70154c05191beaa8ea1664a865a023d019b1147c12460a9059ca07c736731086859d746ed837681c3c0e7a7e9f06f8074d84018973c8b6b0233223392f388dd602db0dfcc3f4d4250174e1faa111f671a1f3c07d045d7d77caccf96680b226d997436b236bd0db08d2b034c01a641a7c0d6b06bb81b001b6e06e80354835a80dcc0d7608c712b141efed9a703e5326791bb64a41656081fc10b6d537aa5d2521d42b302aec09f806744328239f91d987e2851b15584b32c918e4354a1a601b5e599511d6d913acca32b143f15644d189c23ad436b236bd1a56069806b581b98b3020baf03e5366141ed6d21481b3535646ed92b04ad481fc2933c8ddb037c12b14b2f2cac103f8216daa7c565d0a9be07f042dc96286ca8c2dac0b6c58a1251887f085d787fe8262165b113361ffab2d4899b0ff1572345cf9659913363eaeb2c8899b0f0d596244cd8faa84cd83b580fc40f2e43481654c0f94d95407bfb644da43a8abb1dc7b4d607b5d5585dc7cee3d3543267a08028bef6519a376e90541230b2825947431901fe4b23c1ff2b27c8761077d03e680fc487e4b2510ff607ff964787fdc19c5b26c8671433d03b7c1e2e07da2c9407feac96a19f01db4078807d703fe90bb8529e43485910ac94a1da40f0807d4b22d0bb6ae47592242ee16474b240572343f0591a83cb03c9ec81c12a41d5c85dcae470ec7077f01fa2c8c43fdec8b42caac0254ef50bb83c9e0f0a58280ff10b9fb0030545b21d590fb07704481dcd05b6b04b0bb7a77b069027e50465c249459006c8381fbac4cc2fbdb2048c17044782ebeb91d6180175f534a0ffc0fab07e31447d145c088f2c72b5e25b1ac06d646d7a34ac0d300d6b06db81b840dcc0cdb606ca19705e20276243e52817c16d6499e46edd8a385170223caf12d8d62c6c236dd1b748d2b034c037180cdc8cdb522ac0d9a06cb2926c66415d0771e87016ab08376c1efe8e7a1ab38f5e877283dae17dcd8c346e5234ac0dbc06e1033728ec8279889da080091844370a1b891a560d2e06a7835e80d6c51206c5922a380f94847e032e0f9295e2491feb14a8ddb070f039e88fe03d7a03e5227d97728047e032e0271c7f4a3dae21228b6b2c50928cec4dc1ba91bbe8dd60378039ec7af45e726f5c1fc20edd61c677160fba07ed03f580f480764051395349b11c8b6b02dd587585cf962290fac3b8b1f3f0a271e4403bfc1f7407d003d201fb00ec8587342460266c0a8a0a2e1c4c240191d368ddb06ed076747e0239d20856961603f4c5f040d21392208028414041503b5d1db607702c31a2e7cb0ce8b2a77170baf0ecb4fca03b2a223eb8853f28b0261d961f748bafa77b5723650422dd8133647f51f922174478341a403936584d44a781e280f00d84e077321770111d5c8eb00b60060ce2d8346c21219f019f4076e07ed22edc1336573705175795ac1f212a40eca8bb7b027583a47fb83f59176f5376b06a577c2a43b5e2d111e1fba173f6002b05a076507ed01fb81fac54dd6c02ce48ac0a9606cb04c87fa07fb81e590bb95376175e577c2c0f21e611334088e05bb15cdebbcd521dae46888e0f3504a903b701dc41d5c85dc0447571bac029600ec08c1dc4111f5c6e0ce2d77c2c04153750cf8099b044795cdc145d5fe60ce28cf60447d71d85cfd7fe85dbd801825481db8111f5c8eaffabc8802a2d7fca7e540da866da2e9c4ec48eb217de86716bc835e5118d60c6e033e033e89f940fda45bb15de5231c05452bd121420487c57b842b88deb9aab432a606dba1b711b768d2b069701a641abe06b4035c81ba41b0c04fc2be703e5d6a628e2b438b237580dd80dee06eba43b824ca2fb92462b5c5051795ef912ae0bcb0250a76919424855e28d0a17a81876322c64bd57a446f7237581bfe0e2b191a8956a510017d917d6b53105e583e5d6f5cbd8a46dba17441a5607f6435a017b009f8123144ab237fd1bac0dee04672227d94b43db97e808db7436e236ed1a560d2e034c837281aae06b603748361abc741a528fc55e451fee4fcaa9bb4fcaaf17511f45955789a7e515df0af0b5e26a9bad7230fdd0ffa03ff01fe0ae363f5eaf0487fa07fbd4dda27e15039aef2918e02a28f351fcbc3ead0fb00fb7abc90798650c027a8145c54f8172b0726c39e0108c2ba12fd011b6e86dc46dda34ac1a5c069906af835bc1b3606d606db036fc1b940d5e035b036680dd20d5b06c3018f07ef65749456702a180a8207c147cbb293d205ebe5b20f58376ca23686f804d502339113e53d217dcbf861ec50deb419b6aa8342fc0cbb87b735ce51bb60dfb2b921293c1f2e87c142a0c1ba837c01c04cba429f8ae68054a0f31048c02a402a380f828f976a0d073c0231c37ae6a90036dd0db88dbb4695834b80d33507a09dc412a0ce2d71b467b81dc41e3407fe45bb0266e27e55754ae28854c075f83bdc1f54d36ea409571043b801e30a6d63feeae188edb03c494eac3fe41a40145c0a270200b5ae90892089a044d8113809500eab03ac83b181dae840e020895af514fc05740575015c00ae456da423222fbd1bdc8def437c21be51bac06ec06ed837781c9c073c038501c501c3c0e56073b0f5e80bec8b3f459f359080b080b5602ca228380c4d286a1d9cd6d702a50eae8232237b90df086f946eb0376c1bbc0e2b039e03a181cac0e7605f5af5e80a900a8e059f21d711d76d5ea02db014408f4c0eb648c702aee9c5c11910df08ddbac0d55e12b2801e181e1c07aa07d581f88abca8ddb037c01c04acca4a6803f835aa41e5cc7b4a26705451dc795a7cad428c4ead4705b664bf569c2b4087caa554908887f5446391a9ed51e0d53566a07f5217446f5a862911d6a1b591b5c8daf436c21b651a560d2e034c01a641a6c0d4706c381b300dc206d1035481b981b3e069a2890216f2b3b42fbda340d39143752377d0b0c0dd603780386c0e520e7ba71d0400423f01970092285c8433622e3d0ce8841902d80160816bed0f29552d32d0cba03dad0b6d446614fc057402a402a380a9455d747bfa1f291e5cd65251d6a1b591b5e8d2b034c01b000dd006a90373561ca55812aa47f541005abd888cf046b0235c08d80eea03bf02078082409460252158f494201e0a17dec9af46ed839581cf528aa0b44099b2b17229f8150c05450777a3b99900e95b746fd21bb01bce0e36144d08afab16016dab0d48eb50dac8daf469581a600d8006e8035481b98ac10854a02a402a381dcc8eef43bca463889fc7c7239e055fa0773246380c908db7436e236ed1a560d2e034c81ba41b0c560842a402a381ddeca7f0ef3560646edd5fd85f7a38781cac0e7a1ebd02cf9167e89f642c33d7b837a01be08cf6233a092c95b7437e237e91bf68dd603760376c1bd40de7037c022bd08ccd5d2117f55e429b73d9c85f7a19c5190c0d1a0623064186ed55d9877b03cfc0f9d53761d540ebe076b34040a6dc35a2228aa313a900c39581cf5536ea9ba0fab95630b6b2ae8a2dd87874152aa6ac1990144e55cd45bb0faaaa7382dd80ff80ed6076b81e180f540fab03f1016e40d2007f06a90156dd14fc05450543015041e5c8f7f43e5228baa72555d1a9f00400424ca2fb95d80108c0e4d842186f5ccfb0172b09e591b6e86dc46dd236ed1a560d2e034c01a641a6e06b906db036fc0d4406bc036d01ba41a760d6606c3155f0aafe918e02e887c710acc44fe113d953990ce8b08143280178419ae85214250a32ed6646091e041d812f018760c3a042d081a820023cb97cf346727e7e41ba113d955d8833cbf36174d05662088867487bfb55981e5c84cc02a4828b8a9c8556911d68726c5cad45820dac8d2b06dbd4de851701520aac23b8f29bd55598380a1c091bb60dde073d06dc17af4c49e18af423613d40a2e02a4154640f94c99e46ed81be00e0207120715038b81c8e0742074d953e0210c37ae46dba1b711b768d2b069701a641afc0d57035b01ba41b0c4a6b4338a14200ac004ee200882b7964b28cfe055fa19f912de095642ac023bc15de86890288a287d08c009fa44dd013e19012870e4376146a41c6c295e1b9486e6469581a601b6e0daf11d6b7ae8200353f10acc54fa46958357c0d7206d6051788eb4393637ae436e236ed1a5c06990351036187cca3f690919a335d155c0cb70ed2213b10804084f0238cfb7aa7ba34ac1b6e37ae592fa3ad86a781ad00dac23ad1bd721b711b768d2e034c81ad81b0c3e65056f213f00abc3d3420f90b761ff706bc06e5bfc0a4cf345001bb6070123da1689a88c8f6b92f30c8faa6934dd47eb4f5e8a4068b3f45738f8f1161ec6a2093086fc69a547f38338b521d153e055002a881548094a067903e83531116d605b603e92223e516427a80d20549e03d9228a8a79607926503826680a94549f6a5802dd868aa8ddb299201f110a8241ba2a470f7685f7a313816ec47ca1a86212618f340b3f63cf21ba91bbe8dd603780386c1cf609f7565451a4a56107d2828414ed40f24ca0704cd0152816ec0a2e1a2aa376c0dec06f8046721199a25a43e5125f06f8023322339117615dd4376037e8c9141a40a81c8b6b05bb027a8a832099b2a1a215c415cc0aea02bb01a501a4e06920803217c00e988e9a474da1d391bac06ec06ed837781c360e2703a0037dc0e2c0e4f073503a1c0e900dda073d03898a8c045bc0f29048c2a1b8fc917f6485ba0ece81fa5668e37ae48430df6c1b6e86dc4695834b80d680dca06ab81ad80dd25449431e0fdee593412651ece84fc27108ee517a6809fa1ff901285668a8a1f5ffa025bc117609df024483318164e2e7a189c541a25638f8eaa1881e510a95468e091851a342a402a381ef48f8e6a0d016e80fd2b7ae48430df6c1b6e86dc46dda34ac1a5c069906e501ba41b0c44fe27d48ade862752de853f0266c145c51a3434a040191d36854506ed81e511bb53032a792848c29e6027a80a8a53fa03f4a266c145c349c26e2076747f6439d21f9224018189c52de28d1a2a387c74266c145c53ea462714b781f1c8a8e28d1a40190e988e9b46eb0376c1c360dda073d4ac79f922fec93e8e1d9d1fe484218231c3fb269e9a8fa81eceb7ae46dba1b711b768d2b069701a641b940d57035b01ba41b0cfe5ea346cd1902a4011991ef4d1c327d10f6784f514da50a114ed6a78a857404cd14db43ca548100f28854a28d1a1118145c4a180af1b5558200a2fbd15ee057c07cf01f841f8c899b7b7f536b29ba94eaca682b5ee05bb14ba10b445382034853aa87d7d341a9bd11fc50ce28a9f02a881548128e04a506770d7b813360b7605170d1551bb60545037a01bd80df00e2a03a101199119c85b61a705388859fb4681206c1ca6183689f643130b3e855382b79a03073d2080288bf440d822bd66b653761eed0a7e02ba01520a4088faf07bb21a40a6f0918e42db34e082db0d380a233470e0ce28bbb02ef0266c16ec52e769a58be782ba02bac7c914d021f6c0ff6a683536347cf01f847c5a088f04cdd01aa9ae23ed81fec0f6f45150223ca6b54812a67e088fa6a70574083d21c051bb60dda073d0f5e9dc9c19c5a6908bbb02ef105c4a69240846973a1ce14e38f5ea16ecd462a40885740575841e90e028ddb05bb345584cdd204857735508338a2a7c0aa0055102a903ebc128e0cee033c81ec9145435ee04cd82dd80d20532403e22289e99342fbd0dd48ddf46eb01bc00e520e7b691152e842d15316864302a38933c84ee06ed81be01c5c0744050fa19057fe42ca868d0240d870dd4c247f208ddb037c02339113e37ae42db036dd1a5606b4027e0ca58919c8eb5a60ca3551b5f23ad431481b591b5e8d2b034c01ab81ad606c0037401aa41ad406e6027e14ba41eec85481a2aa376c0de806f8071501d08119cb35b044f822bd7cee882f09b944fea43b4a2c0fa5088f05bb028b894248738439d237581bb606eaa4070499693522e7c18ae23ad4627817440cd20ccf036b236b91b5e86d84695834b80d300699069f0351c1ad60d77036001ba00d600d7b0367036ac0d520d6a0373035d8231c527e027e028b8a534847a047d023dc123618400250b4a707cdc0ade452d81484a540099b295521fb9111f490ea54ed01e4447c7c0a90203d9d1ef487e942a4016e89f50f45e17de860a03f931fb2511415980aa8618a0800d29242b3029a90a6cb24e02762213c48fc12657cdc0ade42af019d117ac04a151cf8100109328a2f1383a13b18fdc084f02160247d12bc0d07464385b4855d81265475a8ccf036b236b91b5e86d84695834b80d3006990360035ec0d520d76056f22a9c145e21dd21970400424ca8eb50dac8dae46d7a1b610db28d2b069701a600d320d3606a3835580d8006e10374035ec0d9c0dab0354836580dcc0d76034d04638a46c88fa047b820690942d24820090ade82b3014c83fa286744340066c85f7a19c5182e064c064d0326c0c9c0c0e067783fbd0fdc8ba705bb43ab820021265124c8491420c82069109e0426290f215980abc06744250a237812bc0a2f1383a19700cca0bd60683af9b8190e479216cf181451d6a1b591b5e8d2b034c01b000dcc10310ce90bafa40923ad46d721b611a5c069906bd835d8145e047e032e10cb870f039e836e089f644df026fd22f4223dfcc41005a3f62fbe08028bef4447841311bb60dda070f039581cf4f64e0802863005bb0223c207e8ddb06ed038781cad09be08028bef4269026980eb40eeb03d081ea41eac8f5b03d814765189c4fca03d222ebca3648ae702ba0d78c4fdc90e109f351b4034813f280f48d1b668dbb46c90a900a8e079d21e790b6c37db08430deb90db88dbb469701a640dd20d861ae292339fa0236dd0db88dbb4695834b80d3206b906e501af00dd20d868f633e54a355078e42a551b2a7e502ebc3d2546b50aec0d27034913f29f6d4199013360a2ea1f54a100f4d0bef4338a32180d080c2e18fd0c36183707800517511e847bac4c846721199451cb5b8837d048c289c22dac0b7207f04e78042305cac1c9b0447013306f5caec027d8036dd0db88dbb4695834b80d320d5f06b7836d81b940d5e035b036680dd20d5b06c31459d152e0a2e28b5945bc12acd173437e2afd11bac074c693f04984497a1204a2d11e7e1c0cb21d437803a79a4fc128812ae2ea1655db49fa0be8febc145c514a28b031fc1a280c8520f94c1ba1ec523dfd6988051a047582e990930865c037e237e90dfc8cd746eb01bb01bbc0c9e039e038d87af4312714ad049944ab81285a28207ca5ec521578833c863c7f0d1a75437e21bf91bac0dde037501cf01c3e3d7a7e9f512502a501120674a0a2e046721199a25a04984497b07cccb041bf10dfc8dd606ef01ba80e780e571ebd41bea3da21c051bb60dda18b04a6a88c75094a7e50fd7833250fa83c72111a807c111881d013e20c780c8f46dba1b711b768d2b069701a641a9e0dca06ab81ad80d880d9a03748361880220400424ca2fb915bc8abe1fb3a12850ce88c1e022881784203e84b25fd205a9a845210d0a11e50f247cd03e6c9f9450921f3f04004348143ad081807a227e5142487a3c2fb9a1ca860007e793f28a1243f6e17dcd0df45ff03f289f9450920fd9088f280f14348a1b4d0d81f774fca03f4a16e9b98c1001102d3fca0800881727e50eff84f5143290ec207dc4223031581e4c85d26e9d4fca03b203bfc088c1d9d43ca21ba91bae8dda42a2837580dd80ddb039101ce01c1c0701074d8f9190b6c50981f922fec9144e1cf01bd72df6c1b6e86dc46dda34ac1a5c0699035a01ae41b9406b6035e03618a13ac91a07c7218f0a04c85664a750f675f3283e397ea24bc31ef523ad436b234ac1b6f20320ba2367b124f0b761a2a249b5f2343d189f94d78e6f5c85b608463f3fa842a3d189f9407a445bb3e9f8200341fd081807a227e511fc47a3d4070a03c507247cd03f1c0fcc07dc434803158a0e685d20513c99ca3568f26834813f280fd80764077f83f6c1f3e0a27282203d9da0c485451e6632fcd0f288c4ea00909ea282f9406c3ca54159475a86d64695836dca0ae07e942db325282dd3d179fe4842b40c90b25606dba1b711b768d2b069701a640d720dca035e036187cca3f5107c732d687bd414207a8cd01f42a2816d88f4c063c08c71409915740566281bac9a91d6cfc916f5c9cf31fd9236dd0db88d2b069701ad01afc06b6129d091251f1cbf4a44d5013b88714c9a8475a06484e79836dd15bc8d2b82dd50030f29057827e50fba85955016a7ef32308200b404c5f7c8eb522981b0208028bef63f8a2bdc0af832602d6305a294590bee6801a2ff817fe0f5a07e503ff80cc8069027e512b103f642dae49a410019ff6840c026701e881ebc346d27e50f47a7ea93fc50af00f461e278d1b41f7687dc45b7b47ba7e507648200a2fbd9fc089a604d3818202faa8e1e470fa376c1bbc06fe024c2239c205032444563cfc9a7ee8f18d0d2124fe08028bef457b815f008204fca07dd2c981eddc2fbd0ce28c1703060193019340c9b076f83f38180e0c0e8fd50b2a9f39040145f7a2698134e08260beaa386d1c3e8dd606ef037d81bfe0e2b037f028796a18a7c4022f0917824ca4218094288f7048fa351d6524c63e0dac8daf469581a601b6e06e60846b7ae8555123182b8840190d24499a074da7675dcac8d3808bc0beb42fb22f5e712415099944100117dc86640348031589ee084ce04cf0267c09a004d1075781d641dce0eea079f03cfc0f4407a803d523d5c0f5807ae07af0266c9efe0f1b42e90289e7bdc1230144e4f7a45cf828ba4ce42db89788499b453f01504150c0f3b43ce228b8088ccfba9eb2864a067303b780ee00f1603c603d7c1f6c0fcf07fb03ffc1ff6cf5d03cca266879108b9f27a42ff882a281748714c099b7e494f46431903b6c0f120f5a07d783f280ff20ffe03fe33d348fde3cbe0918099a1e4422e7c5feccbe7235347f6a3f7939289c984e4e679fa253c9c903c3a0ce2cecb45dd81778177c0cfb03b481da80f5207e103fc21fe81fee099a1e4422e7c0ba007f445b713b581fbe8a2e051382fbd39e0108c02a50bb006f5c8db7436e236ed1a560d2e034c811181ade06b9036b036d81b9406bc06cd01ba41ab60d86235a017d115cc4efa42a082a180cd007c947bf2121411d63a1854ea21bf10dfc866206eb037780dd4073c070f8306d773d21ca9dba86fc46fd237580dd80e2f071b039989dcc40d760cf214b00acc0568227f014687cdc8f7e464f023ac295418f07f463f7b23d882b791efcbf674475832782e0c24bd09308485047581f251efcc4fe912905ba05f3a1ce10e748dd606ed81ba81bf6328917d822b9dadb539201ff407fe076b03b5c1eac0fab07e30f22109980b9f02e803fa9190c0a2e0223015284f9433a522602b1c80df88dfa46fda1bf91bac06ec06ed837780de40dff038301c440e080e5f070f82db89d448a26155c339747b5c10019cbe0f6b63c98d3809ce285a208cc236dd1a5606ca06cd81b580b404e8e457302b7c5d4e095644834e86a7450255911ce05e8564d04004251024189ce84e82422c0dfc564562d9a08028bee45f7a2319130e845402f5020b90b62acaf058b8180910ce860e772d05711544233f8919c32180fe0bf4046dba1b711a560d2e06b78366c1b540dca035b0366816ee0466446721160113eff62190c197445bbb3958118c845e25602255915ccba9e08028454022b022ac105c89fa04ab22b199a943cb90f2d39220fa84e481f55078403c333059133606716712a1530153e055002a8815481d7c0760077b01df00f420f9e03ec03edc128e04a5033c81e49958c4e3042894e279dc5a17401f4e8446271422ba816dc0a278ef5054a9c4d0b6e8f21477366750a279c23067145e502f2caac415c415cc0d27080321d311d348e9b5fd8037580dd80ddb070d8389c0e80071606ed3b6da6e081d580ee4079a075701e440f30078e077303c9c958c3f24522d22db89b8c0f2a4846073c013d40a2e26f012bd514fc05481ecf23c7d6f5caec006dba1b711b768d2b069701a641ade06d606e5036680dd20d5b06c3113f89126419e4ecea37691bb6417245551b248200a15c415cc0aea0803251180e988e9a474da37580dd80ddb070d838e81bb40e7a0ece90191671c0a86041723c7d137c0478052ba196203d416e869380a2e0ece8e795fdc410059ab84d12441581058119e08d6046b811b011b40eaa077b81e281e34081e02090251809480b6e25630ee2d0ba00f0766af216e80f04908c0e780deb95d800db7436e236ed1a560d2e034c81528743084460517035bc0dac0dca06cd01b680dd20d5b06c301bf11bf48dfb437f237580dd80ddb06ef037a80e38073c03a60379c1c6c0726073301be01c8e0e1f0803135d41dde8a8626bb81de5664b1bba9ad248930eed0bee45f7aebb81836c07a458b030dc135405c2431e01809193cb28e89fc4172456b48b28338a1bf11bf6907846eb0376c17ae074c48fb054a022348048200a11241134089b075583afc0edc077105b712b18771685d003b4335210aec100643a6237581bdc0446118d0a2e268d216e81d9c908c0e780deb95d800db7436e236ed1a560d2e034c81ad01ade06d606db01ad81b340d5b06c301528088c08c6437c2376c1bf6350c424c2121411d60ebb43ae21504912604fc020022fb9154e063c1b980c7fc1034b40f177806028232a19c51bdc86f946eb037780e980e767af34cd9266f0100517decce742be02bec18340fcb02080209c0c080c0f1e4422e7c8b8a854a0643028b8088c4c1d260f8916020988ddb06fd838581c340e1e073f0c8f14f88892f431883819090a09f74378013d1138c8e9e19c20714d1e5c2db877168b9f0200a2fbd0a94479044d303d6c876c2fbd182e060c25630111a27e42fbd0ce28b6b25c613321182e060c03260326819360c0706070ee2d173e044602a5028ba3f5532a4994c8aea0803217c80be2074c474d23a797e488dd6037601bc00ba006fc0399039a81c0c4cac4200a2fbd15ee057c057d818108b8a85c0628549aba35923d3d088c9f1217de860a060b4c17a651a1e801f37305e08028bef664721348134c060503040ee2d173e05d007a7a1528145c0446027c2c8f11c3e8ddb06ef01c040dfc9f1208028bef660ba2bdc0af80afb077d8209c0c080c0f1e4422e7c8b8a85ba03ef2423039e01c9b17600deb91b6e86dc4695834b80d6806d606db01ad80a940a2e022313074983e4c4b42841317d1bfe87004380a37580dd80ddb037e01c306478892f424284f4864309f110df88dfa437f237580dd80dde070b81cd01ccc0e1f073f818c413ec84f442428173917348bde8cf10f66427e130c40f7888eb024c21bf11bf48dfb46eb01bb01bb60dff038301cd00e980e66248d017090b8087c6464f02f780a820cd7432d05cc82002126517dc8aa7031e0dcc063fe0502440d2d03c0c0484510250abbc0902287c646ed813b991e41c899836391e0e70873a46eb0376c1bfe0dfb4f894ac68f21076403ca23f680f0007a407dd01fb80fa0076504cd4c0782a082a18368c0f8e64ad8f7a851712fb897f08aea080321d311d368e9e46eb0376c0de006fc06ed038186512fa860a944bf445cf81119a35d0369f92415100a820a8607c732f807bd42dac97c88b9f25f3815286460b2907c8d10065f93aca4074dc1528088c3f0208034b3d8338b2f21177605de03d401f800ff20ff625e683f5918ac4bce03cb226687716844605cf89bea4adc1749dc5d26791bb6073a05bb0266c5f552b140d204b8c04cdcbc385cfc78e85f732ec10bfc0bfe05ff8319818ce06340787817e40bf8067203f631fbc18ac0f2f5e17a1118173eca9608008bee65cf22678133e04d0026883b9c0f5c0f47462b12e890a8a05d2719b0f1b42230ca95173ed08617dccb8e462b12e510c000c961e3c22e7c0ba447900f334b8b5a3203c99088c323045cfc99c87ed81f725c5d1e3c3b252bd41dfe4b5a421a07675088c06ea46eba37690f288dd603760376c0a8a0e07039101ce01c1c0716038081c481d364b5d04fd91e9813f4118e1dc803d9d2aeea3ad436b21b656ece8d2b069b0351c1b6e069a04932cc740fd4b25203f4a16e8174ed272173e3fb2640f3e4685f7b2c850b7407e944fd91e980c784b3c07b3a13b80ac04b4246ed837681c3c0e3b1dca3250d09f086201dd82df5d1bac0a473b2b07010389038b81c8e15cf6bc149450f290c8f46dba1b711b768d2b069701a641a540d6f06cd81b581b940d57035b036680dd20d5b11d68fe8c7ef64b2624a2079482a2873d1157c06745f343130a58183d9d69c04b1651d6a1b591b5e8d2b034c036dc0dcd24f239e6064846dba1b711a560d2e06e50355c0d6c06e92585212324a2c1e510a8a118e25820f45c7f2e1fa6173ee2be17de84ee02b0091110ab019de46ed838781c763b9464a1a13e10c400a476faf0c5623f78ee2d173e05d0240691e4048b4c91b1f232d7dc1bb63fb8084603ca96f5c9cf01760036dd0db88dbb4695834b80d3206b406b7835f81b5406d606db036fc1b940d5e035b036680db406e906ad8361a451c1c891c8e8dd606ed81ba80e780e1e0ecebf4f85cfbb8b85d7c7f1a49fc95da51107f282dc4a2c82dca3168200a22ec08bc082e6533895683a623a6d1d3c8dd606ed81bc00df80dda07030ca2590f529a03f841528151c0548079721f291efe85d16ba54a960797228b89538417d16390f8f50e528e5746eb037781bfe06fe72f906ea46eb01bf082fa092f60f9849882db0deb9211837db0e78036dd0db88dbb4695834b80d320dca06ab81ad80dd20d861f9f828b894fc8a8e02a401f291efeb5c524630bef5a2aa376c0df00701253621ba91bbe8dd603780386c0e520e7b1ebd027dd167c8b3f461b2ca78cba0fe5c7b5c15d015d7298e948129960bd008ee5a6f0a2e25302d1551bb60701771f345546ed81be09466ca2e46efa37580de00e1b0394839ec17debd7a059fa2cf913ec85847af7092f424c211d011cc41f31235c1a188c7217441a9e8d2b0370819b919b68cb63e4b47b11ed70ae702ba128d50dd48ddf46eb01bc00e520e7b1ebd02c1c59fcd4151bb606f803808100508ccb5275caf04665bf9ae57a513a12aa50842cfd167c8584594f4a254575b520a5118d369a89415d9a9043fe91337286e1c56871646eb01bb00e010846145cde160a9009c609f306ea5382024bd0930c1a342bb41f385f3a2bb85f3528191dfc0f9e044791f017c648aee0b57b55082240772822407928338b276d0aa0055203be01e84094a067904cd8d7b8145c37aa45750d1551bb606f6037c039bc0e742e5742332115093ce8dd6039481790160e0be7459d2de80855e22fe080286ea039e12775105cbd7a03962217c0de0071013ed06ea039e34928200a2fbd936684d204d303bac103e060502f202c1c111e49cb4577015d015d623cd6aa1350446ed81be81c3c06714517013e115d4054a02a4017d90e70873946eb01bb01cb40e5e03a0816847360a7114b5901a1008f24cf6111e49b044cdb77284cdb5128338a1ce81d363fb421e50d270803217c40e988dd6037e01cc80e8a049845bfa23ac32cc1a481a4ed37a1bb434857e9d0b2a9325054a36bf06714375237691bac0ddb039103a6c200c66be931c87ac03f20ee2c7fd5262d16dc2f5092bf040045f73259c0ce88dca4695836dc791084ce04cf0267c09a004d1075783b9c0f4407a803d5325dc2d0c1e960b743b381ce9125b4200c0f3b42a08d0750a9434451e3739d20803125a01e368545688b0a8f452d0c7702ab0100117dcbc8844cf0134016dc52360800a45717dd044802ee323085f7a37681bf60e1e071d839e82b92c94d5fa7a241c09e0062008aba4a08495c2fbd1bb40e1e073d057257e9e8c1b4278103482230176591842fbd1c3c3b94481a323c8627031580bb324ee2496323e088c493445b5924d98fe23f6e924e8a27690104015f232fc981bb60dfb070d038781cf43b941a862126113ecbf4f8f2947f103f60289c475a86d64695836dc64a407e942dd0e59948ecbc32144f24560ac00aef4d810255908bd205a903e4790240681d580f220f2f03cc81a4018ac108c1f92216e81e5489ea0517073c05d8037ae46dba1b711b748dbb4695834b80d300699035a035bc0d720d7e06d501b581b6c0dbf06e5035780d6c0d9a036d01ba41ab60d862451a376c0e020e0f072381ce81d3648db42b4819a836488671467f031d80cfcc8ab1a0f48b703c8323390ad048d0078f306790ac004610577b205939bc19d118ecfa6e0932c8c3056f22a9815de856102b0025591e3c8957241f84a1855d02bbd7e949b0204ab219d168d04816463b011607eceb09041ed48ad1f32813f01e3cc8220338a2b79154c0aef4563ab2282b402b5a4554178154c41265914804fc203a0128509591eca2a0f1c4a1bb40e16070f038ec0e500e670735839e81d1c1d9d2440122480f20c82742b4106790c791c4a17dc8bef42960fd3d90d6856820cf2f96c09f089aa030b0306d186e0602431c82bf8184e8c9f364904004200a15a4150c0668078fb21c9135409be0417210940c780a064228081a85f7301e909f0860e04e381809682230fa0932c83e2425825590e008e06437601bc01d0e0ea6074f121440942c852428404ec90ce28c86055d019d119fc067e45eb819849016aa5e157f067a0932c83f20cf225ec097830907f77049945f7a255c179604a1641f83c7982da84ee04b3813e10c2d1786157cfdf20800840144b7817b0121e056124180261d08b008ba0417220bc17ac323d1035040143842c8490de0066103aa02e790a7c9138506d249603c82f99409f8419e42b3113f87eb6f9ba18ad204e08c40461240b11a3d12ac8bde0d81023bc4b7417b0121e468d0be9451502e93f2484b7811688d1e85ea612147900ee50a2764a50bd702b111388507adcb44634100511ac04981dcd04014338a235811ae0780424c262552b4cbb5f437e217401bac0f0743a63d779f93c6ad84cd87d1da2a41bf18f701bfa1336f3221bb4fd3a18ad13f60800842a30810fda42dc07f28643019908a0e44fc45bb03f9d16d607ee462b0d02d0ba00fef626029f280df88dfa437f237580dd80dde06ff81c981ccc0e1f073f818c48f9cc5f013ef0b7f42e122f785000a752080286fc437f237581bbc06ea070f8395c13ecc3fd6693040145f7a2bdc0af807e107e581f797d383eea1bac0dde039e0387e3d4c263c0994255a629819d2154e0ade455d819d144f60c7703280498c290c2fbd595022e213ef0d4f4354a34ac0d300db706d788eb4324423a9627c1005167e8b3e442327088200a1cb16a0686f0021101c404fbc416dcd4c3fec85842fb918ce16828f1c8c568a2b0671635921530153e055002a8815481dec0f3f07d781f601f6c09470252819e48d700690062b011180a94476f235b81f49681685d007d3a5efd1c8eaca046ed823a969c415d8771685d007d3b1b810b44108c0e4d873c05d8037ae46dba1b711b768d2b069701a640d680d6f036b036d81b9406b606cd01ba41ab60d8623a4a2b380a820a8603e223dd9090a3e1c5d62813b87cb61eca0802c70246eb01ba81bd40e2b038e01cf01d0c2fb046fd237ed0dfc86ec06ed837781bce0e66037c0387c8e4c08ce42332227c8e5a8508045fa206e33dc1ec909f833520aee818f01eec8aa70a0504004200a2fb90be2063c238881f118e2407b259a90ee35105cbff204178287d1034b35e058d8bbc06fe101ea7d36f99608028bef5fa7a121414f48a77432d0188009e00cd7460da20b9193c0c2b04750b8686f3037b80df82fb04497a12611bae84840242823a811d606ec03e223dd91bd607160743913f88dd88508045f919ec463412650f6484fc19a2a1160154e46c9431e02b79097405024256098e83e9217900b74339f42f511b0d0dd48dd746eb01bb01bdc06fc06f581199125e8498422c0121011d608bf47bb2142036460bee435a0366c0dac04fc1848417397d8237ed1bb61198437c036dd08cc8d2b022c01b281b36b7c60d28e5ee0bc8467a553a21ce166801cea8d1204461f9391aac18ac054a05173230854b8cc7c68680a2e1965b3269944b1a811bae8dda4fa3a2f5e34a419c5651286ea46ed27d1d1bac0ddb02310381c0e020e9b2282867e83760376c08c20e0e084f81c040e75141a17940bde154422b7c4c3c2fbd0ce286320635018d80f1007ac07d703ffc180c0606033b019e00cc919ce13f622be0b4405e48b7105f442f60172812ac88e70b810690062b1176c0fe4b40b48460726c0ba007f6422301005190c054a19d289f28898086fc46fd237ed0dfc8dd603760376c1bbc0dff03830385c0e400734074781bc40e08070a071f01c981ccc0746072381ce81c3e0e7f0318918a517963d4204ab224180bd8463105f5a28b813ee89f662f8118e1098205611783117c427a4261d8bfc0aef42300dfc5137612960ab9040142b8815d80be2098744672dfc5084027de0800c5ee42b8815d88c1608ce423322f9d08b004c202f5025592bc4919857600239c114c0425036e216d1162c081a469702cac6822863c05c3226d80db40c9e184f05f022ff0100513ee89f662f802e190cb2c5f944df01504105c84f01f2f08e704750a00012acb7f1130f0401464f0196519ae89be032d020b909080866173d040144238b1682fa228b80bd809f744fb2255911ce45e10577a25b92bc4a28e04ef05658200a15680ab0248204e32211c5c3417908b8cc5d2228822ba80aec05ba13e50d4c2260416e8651286ea46ed237581bb6072e039c01c040b5c8be74455955ca28b07f682bc01d880f440f9e03f083f2c1f7e8c5602e83f248338afc9d0cfcb2081d3745954627116d118ad155a0802c5af444d0227818ad15de17de867162d4a30580cf80cfa8a21040145f7b167915ee057c07cf01f848b400c561f7505b80be3859c862b116608b34b4da1fad456903e8453083d22f9500890d2b20ce2c57f42ef01da80f5007a903f001f840ff40ff703fa217d10e70873a46eb0376c0dd40e5622c0915a87eb416e062c0d5060802c574444d022780eb20ec603b4315a80eca8b0702dc10ffa2afa3cfc0f4207ce07cf01f601f6e0fa762b481f410ba0f2220b7005f6439c21ce91bac0ddb037501cf01cac3160692d040145f7b14f08a84455622a7a2bdc0af83e9e1f750bef4338a1930193607ee5a50a16e21d4c100517dec530440f820980c1007a45f2a02c1c21e48ddb039401651eddc2fbd0ce28c6a031b03f690b70deb217de8b2a229c2305a288514d1099c07a207af4530a294215e01e8c0fce02dd0f1e58a260ddb1ba5237ec15ce3e760931451902dd0f1e50becb49c06ed81ce10e728dfb0733837580dd80dff072f01d05c8a419281ffc0fef42e83b8b83b603b7995c416e86512ac3a0bed0bef4338a182818d4063602dd393a824a0239c2ab82e6a0b7513f22b2217d20ce28cea05e50d1890bd80956455bacbb82b435c682e93c4585f7a19c50c94064c064d0326c0c9c067a076f83c5c1ebc07da07e703ff8180e0c0e0675833bc897607ee626511378145c103f46ed831581bf63c8842e90d4303cd4100515d40576062b0f2210ba405d003cd23fbd125ea9d459d281bf10bd804664467237580e6815e2421805ce8517107ac18ac3c8842e9017400f348fef625fa2ba84f94bec2207e8ddb06ed015297d842ca88400079a61d5a11e887f8449c4394a39591bac0ddb06f5037fc0df0073a225410c7912ac85763149040142511128110bc3a4e4463a15d812d617da2bc408c74467228ac45fd11c8892a8a2e081fa91b01bb60e678487448d44bf0130017d68e7646ef01be4145c119a0802895646ffa1c010e028dd603760376c1bcc0dee039c037dc1bb40beb42fb311d910360432042f0e939167488c7428b43aa8200a1229105c8b972b110d1e02b882b9815d4057602a2911691bac0dee039901199119cba4e04bf1116c12ac87004376037ac1bee0e3a0244adf5c45fc259a121c10050dd40df606ff8385c0e220e2b038e01cd01d0c443904ab3112c105c95e2858d040146430217808623a4e429e037bd0f9886ec0733019048442197f03dc22aec887434a11fcf05b664cf0400424ca25bc12fc04c00233237bd0df086ec06ed81c501c6c0e6603a083878883284250487012181fde87cc42e8862e97cc006e14695834a81a9e081a48c70128508dc12460802882e44f510ff588140fef448b217446fae053c43dc227bc144c356702948f8682e62243c166e34a10200a321818fc05c259b60108813f404f859a284f4a16104018200a313887b08ae60575015d887de84a204bf10c7808ccc2ce219d3735a1f221ca51cac8dd606ed81ba81bd40dff037c065d0ca64e93845fc1005859c433a041721ba983e6187b06eb01c241c36071a21a009f78200b0f09094443c3059f210c887988dd606f701ce00bec896b87890df60af101229172e0beb473b237780df20a2e119d41a91cad43c04517431e8200a2cfd167c843221d9a37580e700beb426002e5c12ac848a494307008200a1ba81bfe0e4e041722559855c042122770a2e87510b57115f376d1ccd437d43752375d1bb48dd603760376c1bdc0729039901ce01c740e4f073501c04207e84664467234780ae20aea053d01f31492c438d44b5825982e0c677812ac87b8445d01308144c0b9b05f3a3fbd0b2805d1059d22cf916ae0c4e1ec50fe78200a3218857c8d1e02b882ba80a8a4311218f10cf0105cc2ce21a283f9d86ba8dee46eb037fc0e0c0e2b038e03a186fe20956453d01904130ec22102f601f311fde85d17b1504014233223396fe288ba0218022ec1bac095643dc237980e34070042db02898115e86ec1ecf8a55c1cd40f8642e70d59d0ba23fbe0802c33f0233210c0160e2cea0a54271a1bde86ec073334a18200a206e19ac1005189c0b3f42108211d22e50ca11bdc8def46eb01bb01c9c0734073302c380b848b7f6101a2f7c5cdc1005119c8421041f817090e648dd6072701cd08436578a080287294395239591bac06ec06ed839980df0046644672dfc50843093a080284a204ab90bf10e528e5646eb0376c1bd40dff039a01cd80df0073a0cba01199119c88bf4218025ac0b9d07d2080284996163820b9859c42eb023322339117608ab03dc23f9d0b6c0a260e7801285157cc99e1bdc8def437ca37580dd80dde038e01cd00e6c0e66073b029e80f98b4a12121a2f2c1fce88db047782f9d1f0cc2af02e703fbd0ba2047e1f300d74915b6124608028c4e059f210c010cc0466493d89f68453023391bde86ec073342c0859fa211c4fbc2c3817962dfe207e8ddb037d038781c760728072b0399c1cd6426903480151484e2427d2133c2a582c885ee86f721be51bac0dde06ff839d812ac8beb42f6421e8200ad2841fcec290023322339853a8b0e849d040144172dfc510be08ba045d8375814f604f844ab2624d1bcc0505115f04014643037b90df28dd606ef037fc1c560e86073b025590c820beb42f601308130c0fef610f10999bd6c10050ba20fef45cda17390b2205ec041722c380b84a46c041f90638200a3138167e8b3e44fb227dd10cc0847105d0a7e02b8426592364243a110882ea124a37fd1bac0dee023322339837c8c4e0348027a8151c054803e623e1984aa0a27849b040142e883fbd0b9c8591059b820b9107e170a7ac235d203dc271347f3d08451bac0e2b07431084c84848bcb492504014643025590c82421b437ca37781cec0beb42f5017b009840fef610f020b9844234a107f3b088d189c0b3e458b82a380ba223ad43e6236b908fc065c069701b442e4c1a400ba2deb6144c07b844ef05118200a206c0b2856220802846644672dfc5098408ba021082e6da65c91b0841e255a1bdc0738207904016103a39d91bbc06f9023322339107edfc617d685ec21018152023cc1005103608466997048c02a5106e11a3c05710573015d883c4c1eb024c307cc674a65820bdc2f9e0dd48dda46eb0376c1bdc070102332fc1446741bf11bf68dd606ed81be008cc88ce5d27025f8af1424bd0df88dfa46fda1bf91bac06ec06ed837780dd40dff038e0379c1c6c06f8072b8d4c014f419740233223391fce87cc43dc216d80a820a2620df2313883740f864294a14a952ae09be047308af8200a2cfd167c84216a431c9b1f9f3d8aa0db028b9275d068c8354049860d381261145c1960523601be512ac8dde0260226886fda376c145c40fe1bfe8dd606f7028b8cb041ba92166d426080286ea06ffb1799bd7216d8393624d406dba1b711b748dbb4e780ca985cac2ec00695834b80d300699069f81ad00d7206d606db036fc1b9406a206af01ad80d7806da03748361809f80a2e20be417082a50f2e82a50f6790a900f1f4919a2fb90ca00cd7465b8c7fc30143a6dfd0c28a87b55057015bc855624630bef43c82158009dc0aef5fa521c891bb60dd606ed03878772684f8430b0eec0451486623b3104c4056b10378828cb9f242e81051c81781b24463b1053d193e0650783f0499466ba341d197685e10250a12e80972c24230d2febe81c8c14043fc23f5981088b76673b40e507eba3dad827237ad07f52b1ca077c1001174c8b872046889ec0f948560033a233f818ec410b448381208824ab0814328065250bc20521441d847097fa03dfd12ac902f4475815601bb60498438281bf11bf48dd6037601cc00e7815e2073302de812dcaec77f333081432806525135e05e1023805218338a24bd0df88dfa46fda37580dd80ddb038881c700e60073c03a60399816f4067e607ba34580d102ea77f7b0bee45f7aa9010a7c88eb04f38bb1c6fe0306e13d43d7a205e01f2909dc048504fb224bd1c3e8dde0dfd3f2768d70f2e478f21e580f288b7611f5353285cf8deb473e440d942eca3b787eba17507f541fe11ed4879643e4a13b80ac040cd45cf82eb86f5a1fd281648b2a1bec217400fe884851a862f8710df886fe46eb037780dd40e2f070f81465776013e20ce2bd8a45cf901f981408bbe03fc302c90ba040af0fe90fd6604222dd9a83502a10e648e6646eb01bb00dd40dfa5f610499603a0128512b4067458408bafd11d63dfa811c8b2a02e81026d80c8d1ae190c0fea47b5ace944f942fb0437e237ed1bac0ddb06ff8397c16ee65d2174c865c1902afcf8163c0a2f1778029a94a0805c60b69067145dd817780ff08fd645bb0be7879721e587f3040790f291157720b0499603a012850958314c24630400424ca12e8097204b802da2c24016563411458d8c7ed58148639040d228bd0cccfe8a08028571057302ba80aec100643490349c7e4e3fbf03a623a691d36874e474f237580dd80ddb06ef01bc01bdc06fc07038386c1c4e0740070701c581d0e0dda073d038981c0c3ff042f8817c00ba4079103cc83cbc211805d0122d216e8668e0f2a4e780deb95d800db7436e236ed1a560d2e034c834fc1ade0daa036b036d81b940d9a03748356c1b0c4014600a83c79771ab41b1ff9027e80a208460022f022ec12ac882e4477096e831e3e9ba0081004456f42ab833a4155833a41598800a0790455d8f9b90abc20f645eb02c686120aef008b904995fa7affc87fe80f1e455f012850ce88bd604ab8178418ec0d0744ab283d9121e298a6121341b0277114e85f7a3219f534e74808cc88ce422c0227c0ba4079107952fee90f320f2f08cc273c05d8005d006dba1b711a560d2e06b7836a81b9406b606cd0ff48143689c7027c226a8203e6c9209328abe0250a19d117ac05e1063b016d1165616a616d63fc442bb0401916dcfc0616dc0a2e02db0f45c3f4c652433a4fc9c0ba41dca789a09fa64730cbb640b198c1aaa8f1e8338a8efc72ae374a45f5a1798b45c17480ba21faa0b748faa0c783d350c930bee4359235991a560698036b036e82b3a180a157614da1076160a231cfa6e136e309e0ce2873a1e50a2f5c0ce885f4463b01940c90c83d8c90c2dd9fca418f07ec43f6764cf3f9046ed83a6c200cc5c208028bef46ed039581cf43d7a059f22cfd0b0c0b0e691304995f4d8fdf87ee68abb056f228691556a5627ef43f67056f21558d92419987eb80ade4284883d9187c8b1e174d0bee5facafd7048a89c045b98014090bf004dc4228ae51856f21a04918c12650acc0abe0250ad14833a4126579b63f5c056f22af87cce12860d026c920ce88c767cc50499466bafd510acc0abe7cd70bee4ad28df7050bc2a9c24e88baa64b027de1c3c0e7a0db82f5e992c41c041c8e073a074d82bbd36040aa604ab22b7912de2afe5e0e19266272f4d65cac37ae45d3236dd0cb80d2b066ba372893a4100117dc863c0bf7afca87a70081a420d020d83fb084e512e6860282e2017147308c81615d4efda1bb4b3ec7ce73e2c468f015c415cc0aea02bb040190d240d2703a623a691d36874e474f237580dd80ddb06ef01bc00df80e1b038b03a1c1bb40e7a0713038187dfe8b6b1f728fb6df8242599236c767469663c881ce9016d83f4cfbe91ebe0fcf1e440f3207edc10010932beea4234011a4127e0774077d83c3c100e080e049b024e863f8bc881a2a0eff9f7323d681f943c887a870a277dc704015f6f8bef8200a2fbd7d483edc457b815f07910f6fe7db2bc881af1b4de8ece8fb4d09183c881f50a2dd9aabcfb4079103ea50f29054509250465c365a1cf01be20fb1522e4318e12bf2962130fcfa9439362796066da19b91ef4a7621f5d81fa50b74e74a17de8c861783819215d803d8a06dba1b711f1c8d2b0697035bc1b540d9a1e7483d9d68563b934277027e8143e8c3f0c830b76696707a007cd8f221ea3c1e90667a1e52479af91a0fbc844802dc34ea82002126517dc8568056b0fa20103488b6050da13a80858060242da212e80942895a0228816a5184c53d20800849945f72114029e889b6041f018090b52895a04c7212e8097205b4430f0a1b821e2100843bc18f0280c1790642a9fd90bed06ea4c4fa4be91bac04c059eb0499456f215780942867442f0aee482f0811447ca412ca15760ade42ab325783408327de0fc35391a6c06e4066daf8cc33741001080289c702780286d105c88b6645507a442dc07a6824ca1268095c095b04af011b872d4126c29e9054508cb849186ed83769f1f4391c0e7410f245f5a19c5689c9119468d9b2e9a42b4559ebd35458200a37681c3c0e56073d0ca90105cbd7a1be284fa865ba1748200a2fbd15ee057c059d0fba85150f668200a2fbd79103de144d30269c0ee807a007ad03d7c0f488b761f0eaea190918d6a613d4f86a125e95ae14ef04005af1828b80d2027ee51df8376c1c3c17d542b801528151c054803c721e791e74a2755eb087f8c1e6ebdf4456d82b3c6c64bd834427821387ace3dfb033727ac066dc1b850dc88d2b069b035e81a9c3d684df906715ae901e99697423f5050f2287d0cfc845e068d019d117d68650039c219b91bac1c9b46ff8c9344ab412657b8a893f077d83c3c1e2c0eff45bb0f7580ee4888e6aad048c18c90f74914fcf22a145c088f1e4529fb91bb60dda070f039581cf422755ebd026a87b1c2cfa08028bef5e500f69115ee057c193003ee9145c088f2d63088e059d25ac50e52872a472b2395d15ce051606eb01bb01bb60dde06ff81d301bce06f8039d043c90dfc0beb424c212d0bd24f52914fc0ae71ebb22dd9ececf35032442a383c84223c08028bef53f72376c1bb40e1e072b039e87af40b3f459f2f639108e0c36691304015ec0813e510cc20ba6f5c85b60e4d836dd4926866e4695bbd8820021068c19c2fbd7af40b3f459f213e5161e062618372ab117df05f645f5a2f28b45c3e7c0fd806901eb0027a80a940a8e02a401e511f1c8f7a5eb08f519144ed74a147412460dac8dae4695834b83ed80d7b4df90a266acf04341ead03d9d144c04460abb879482a502a380a90079447c723de96c64b5eb056d846395e2035d20e7821fa90fd28b6b6ea33ccc051381991e994f3207cfc3d9d0fd28a2b789f3cc80fd927ca17d821bf11bac0dff038302559158c045e02f63b91820021098085016d264f2ca1a0c780aab4a6b3cc807cf81fb00d2009ea05170f44c798abd16121d03d9d7a2e07e95bd72deb40b6c0db7436e2bc1c39362ec00695834b80cdc8d6f06d503669e74c1791ba6410d03b3abcd96ec30b6b02dd073c00fd2b7ad17838726c5d8006484337236dd0db88dba5563834ac1a5c0698035a035bc1b5406a2035b036680d4a3cda03ca2463879d204fc024caf3c86f863ceb124f040052cb810010932983344270124508e284ae303704004abbaf36c79bc183342130213c08500a1b42da22af85eb41001106c04180b530680364904465f150dda46ed8d13922328ac736690db746dd234ac0d300d2a036b0359862725fbe15ae0ada1e620f31d16ecf22a0a8a0a2e199207949e5f0f2f1781c079442a1032ac7bd42dd8145cca3a1f3e07ec1be9216e8145c3c0e03f4a1e516f5c854002a1036dd1f1c8f7a46958f1c41b941d9d1da02376c1d363ca3066f23a594dfe43260ce28cbe181c067e85f723258192e0ce607e783f6d16ec3c8a453f02b9c144e3c8f421a0d4541fcc85b6031e244e83480335978a0b5eb02a407c285170223da2bc2fb916543c454325032580ee0078c07af83ed81f9e0ff607ff83fed13360a2e78f105ba6a093c52453f0f1cd0a8a05d90f333c6102a2bc658375237691bbe8dd606ed81bc00e920e9b073d841c40ce0b13619bf079942230ba9c781cc492200c874c474da3a791bac0ddb037801514150c06fc06ed038180f3287c242233493851381a41189c15283ccc16e86938d5260df0070107238c8e512ac845e05630be2c46342fb977c0863206330319c0c680ce703b603b6c1e1e078907ad03ebc1f9407f907ff017e40bf8067203fe2266c144e3c100c0a81ed978248a7e056d015a42b3a86dc4697035780d6c3c1d0797a2a1c0a8405005b9804dc9e08a40191d368ddb02a082a18088c0f9643e0266310be440be7180efea088cefbe0a100690781b0a2e77cb159d46dba1b711b748d2b069701a601a540d4f035b01a9477fa843408b903cbd145cefe2145c3be31df703cbd088c054a1df7a40190e988e9b474f237581bb606f068270b6e4b7f049948c702499124e92304a6e2257812b60b6f56eb048c022333638567015a46e60602a77160ed603c303ea8144e06901dcea1231debc32dd07b427a871fe840045b70954473e48ace02b482a18776207f05bd7236dd0db88d2b069701ad01ade0d5e035b01b101b3406d41ddc03dad6772059842140d0456698863949db04004284013f03808863c020d092b99e141689dd5c1005137c09ba0417222edbea4100117dc919846dba1b711a560d2e036501b580d6c05a012caa2c69dcdc185992c43cb90a8ae7ca0850060259a6210680830402e09e4306e1bb60dda070f039e9dc6c24184c3c573dd9dc26580990255a13ecb35e13ef099b1dafa2dac0b7432b81a058ec580fbc0fe703c081e980fa407f207ef81f441d9c3b66468f040190be4074c474da3a791bac0ddb037801bf01bb40e060513bb6c99a3b41b9cf9215140a820f2a47c7a7675a4a41a40144e39f2453f015141e548a2e65813b141d8b0e4106fb007de07f381e040f4c07d203f903f7c0fa20ece1da2a29f80d2039f2456d815280a900a8e1c7ba3ded1f1ebb1b4ff1b9f984f5028b87674869419f0b39486ed038781cf428325896247882b0174983480ecdd0868e6aa763e0f8f5d9822a18763210060513bb1a87bda289c71f2900643a623a6d1d3cbb1946eb0376c0de0054506f701bf01c0c0f2a59b515c982a08ec64200c0a2771f311726c6535f0506b198c03da22899cf943aa86fb01e0a08028bef42d10e93114fc0ad7056d015a46c663ae944158105811ac08d7023601e281e340a2e1d7581514150c0541077323bbd0ef2ba18437e237e90dfc8dd60376037780e38073c071b0387c75dc187e18370bef44df856e04fbc11180a8a3b9a0ce2bab542a602a7c0aa0055103b003bd80f420f9e03ec03edc094a3ada421a397782a282a180a82079247bb21f11145c3ac502ec81005205e8ddb037b01be0389a0466445fa217c749c0a774ad7350c85f7a1ba91bae8ddf46eb01bb00de00e1b038d038e81cf63ab6060da13c466b827da735a2fbe7564878807d73aaf9d4ea3c5c0fb4040045f722db871fe919852a8836dd1a5606ca036b016804b2a8428058d04cd90c048418020d24d89d40215d80d240d271d49a3b1c0fc20545054301505d2c410050ce2ba84033f23a6d1bb60dda1d44a22681136df22750a84460ecea15143c74e729ce941da80a8a0796422335b68338ae9c5177605de03b501ea40fc20bea439c237580dd43a7302a287969944828b9adb4100574ac848c1d312226811360a2e0223011950df08a8606ed81d711bf605d932450a8602a08e960088c3a5943ba01e80145c0b6e4c3905d962f707bc513c87c682a281dc80f220eae05b70e93d0868e406145c98720802885e226b36330200ae858742688cf046b02538129e0ef703c503c68747c8d1e0513b9f283480e89074683a3607732e7c9144c0adb7425054a02233a30821a0e8bc1dcc854a02f218958435845c90d2c8d2f434d249291a5c0698069b0289815b6e88a74328a2772fb06a00367036580db205a0024ca2fb916dc32dc73fb0a2771ff054a0223092b875583afc144ee7ce144ee7da0800849945f722db865b837334695834fc0d940d9b036b016800c04b2ee5657a2c6812f4059a422e21b2508525f5a0c04b2ee5657a25e822e434a91a5606e131c139f143c201f500d2038f871ff39e042a601de80f400f9b07d701f6873ceb8ec022307919cf2215d873a4401a71d807915c7b015298bdce6a11a3c0aea02bb01a481a4e39c7421a0e7591dece3e2739439cb5ce923bedcd5c1d311d3c958046eb01bc01bdc0e066e8539c971f10f5b69bd0788078b90068338ae3fd0ee80ef6077d81e201e2e067e43a623a6d1d3c8dd606ed81bc01bdc06fc06ed038187366b2897363158059b50d9383b94321816b6b74d16b509bf0dbf09f785b7261982233952821884f49cb2210d072fa399b477b01e841f3c0a2e03480492822e4079242a539469cc9a3bec16dc0a2e0846045c81e4e854a4c390bef5cc823059cbf4100517deb97e4269026980f60060503040d4111bb60e1e073f398382728c3e8643028b82faa84f9454b0631851739599c7ab8fd9944a823851702a5815de9da06f570bee5c7fa42351b9486e6469581a601b1c0d2f06d782db80b34b2ce4aff0bee431d028190c245216119c95846e9506901ca80e54472bc395d5b270f279c7ab9029cadad9383c7428b872a4395702f205f6839c239d91bac0dde037cb7f5843db72c9b27079282460e5090bb205e402fb239dd0de0072505170152999d4cce90e448e4759cd072485f7a19c57246860a060b031a80c6c05d902f2017d90e708739439d239d91bac06ec06ed837780dd40dff072f037ec0df2328905ad216b9667a8589045582b9c6fe2119a0bb205e402fb21ce10e72873a46eb01bb01bb606ea06ff839781ccc074106fd8e440720c328902a5333d8200a2fbd15ee0afa057d8181016b48b5b45bfa11588a241ec1ad4c8a284fbccae116de1d9a0bb2075603b902db84aa2cbca6c6638f61c7c217643b942db941ac2db929a4df60795417643c8c123071ae875e03bd03cf81f3407d603ec83e7d0d200bee45b70e37036448d2b069501b5871bc0602596724a800d92b7ef25810b1a0cc8059a821c821ac10de1172517c8d2a820022fb97194899e077503cfc0f5007ac03d703d79c6641a41a22c1a40145c79aa17dcb8af42ff02ff80ed80f0f02fc817f00ce407ec43480c52c2b3a8db7436e236e91a560d2e034c034a81b7e0dbe03528371822e40cdb4aca866e9c55a3b7865708b6e0ec90bee5c4c218001e2c0fdb43480b299248606e1437224ac11a560d3606950353c1a9c118e04932cc75b7bcdfb40fb80eff03e803f581fb407ee03d201e001f74069005170e2200fd28ba71bd687ea8200210050ce28ba702f201fa96ffa382a1c230dd851ece91970c350d59c1ef485481c2bae1686fe28dd6070d81ce017d484c204ab21c010dd80deb071d039b8117e85ee57660109410be085e068b860cd09f0853e020c840711f1c8c37023f046a521e422ac0ab008ef24f1046646f721be51bac0dde06ff81c180e6c074c0392039d817d4b84804ab2bb30ae642618098058820802a43e0cc608c5917d48ddb02f5037681cf4082e4e26a22ec1bdc8dd607158e0b41f1c847e0c5d219700dc28d2b06cf01b400b782e3e0ac009e61badb7d48200a10d06ec2887b041721ba91bae8dda46eb01bb01bb60dee070381cb80e700740038b03a1c0e020712072d82fa9701e32b204ab227e80984dd8208028c860251022ac08ca885b04172375d1bb4b73f43760376c0b100e6e072d891c40b4232b24735045402c4811082d6a88ce46f7237581cb4168608cc88ce422a022ac48c010060c1c180a0d320c1f314137df4435821bc6fcc37dd02002df5840d41001102e31921bf082e9c78342db84624bbe66fba06906c9d0b6e68c70c3b13b5056e08c725f41bd742dbda05c13b9beac2db88464158029e41c441c56d782145c0a961936241c51cf48e7b46ed81bc020988ddf3b3b057608032ccf0232c219859f44639a26c10010b6c1c9b0324273c05e0e066e436e236e9231c0d2e034c036680da806a50493a11b8106e041e02d4a1a005e3c16d8324416d9786cddb91a342a5960bc17900bec8738439d237581bb606ea039e0395868a8d25a6f2686ea46ed2377d1bac0ddb037801ca40e5c0e5b073d862a00b428d1a08028c8604172713511760dee437c237581bb60e2b0743039580a2098a30c830bef4338a305818d4063603c503f69468c8baf0583817900e5c8e5e46eb01bb00dd40def03950d151a92c100511ac08da078d376c872f242542fb41790175e0b0702e024a0c87941b591b5e8d2b034c0351c0d524a862aee3d9e08ca88ab04ab22f68158ccd1617de8671422b0952518f6063e060da19f91a3606400a230ba70fa387675aa4c2dbda214115863fcd2703b3a05f64949a1ce11cec8dd606ef037fc0df204664467222e88d941ba91bb48dd606ed81cb80e020e5b04ab22f380b425aca105c90361bdd0d4706c732e09a4e1d9d8200214090838140208bcd13e6bee363d1b8a22b5c0a8a0f2603cc01e680f2c078e078d83cbc0f321d9d5b12837691e548ddb1a8222e9c1e568b6e02c6095442cd42fb96dec86000300819281dbc0f1607af83fd81ffe2ca643cca76750dc286e44958237691a560d3606ed834a81a9e0d4e074d84638124c9006198e8c5c1174e3fba0800849945f7219c56c7636bf42bc815e815ec0761077d03d180fc007e407e70101417ec0f2642cca76751b1c8d8f4364a1ba91bb48d2b069701a641bac0ddb06a781a881b340dbe03530371c0e700701074d84638124e866e4803011c50ca4895704ad8257819fc0cff04ab219f90b500bda0db40fbb9b5701e600f34079603c703cbc3b3ab62506ed23ca91bb6350445d383cad16dc058c17cf059a85f7a19c56d2a3672460b018c818d40c6b031b031b80f101d9d5b1281ba91bb487f246eb0376c0bc8072e02d7222ac144e32390abb8f6e8338a2eec0bbc076903c201ea40ff204a607bf276756c4a054803752375d1bac06ec039c037dc1c740be745f522e9c0ae207f442450d935b3d4cc744934336d31743644432d01f25144c053e42770f6a85f72d93d18cc0c6707ad03ff80bf206720ecea1ba91bb48dd606ed81ce01d36100618b822e9c1fd6b65503f8a2dbc0c8a86dc46dd234b80d300dbe06e3128182f202fa90bd40b6e02c60c84c322c289c16dcca7e0dc286e44958234ac1a6c0d2a06a783538663a48ee0cdc8cdb465b07c9423b8918e0a8b921085430d88db1a413380f5007ac07af03c6d688ab6113b3b0a276c390b6e657135eb0337219400ce8923143732373d1a560698069b0351c1a5e06aa66510b6f195c340b85f7218000c020ede078b0b2996bd61e6608008bee5b0821338133c07a803d603d781e369d9d4f352cfb06ed42fb96bf08bfe03b603c3c0bf205fc0339056751e5eb14b06dba1b711b74b5eb0695834b80d30066e466da34a81b7e0dbe0352959585b732a085cf8174848b4879803cd01e580f1cc9b6145c35ed6bc5088f0fa105b60447b5598370a1b9136fa8d2b069b013141a540d4e46a7088f0f4935df44cdb5d384fd0a1e89d60d7511d8e0efe07cf01f841f8c8fcb03f408e6516de1f7a6b7e05b60fe11fe30c7021b850dc48dc64695834b80d300d4f037481b08231c0674424ca194015540c760683a178548b4d6f50b6c1fca6b4e848c1ad30d6d86b3cd6c20e5886f00e21067145dd817780f0a07a902a5339f85b7017640b6c078203d303f9c6a941fa60802b55817df35a542db0ece9ad1a16d83c14d6850b6c1d9a6b3c359d42db0fdf82db07d29acda16d87f3c8e8515d435921aca02db80f28b58e44eb078145b78eff85950d56944eaa17502002d600246c066e4918a28f81a56069c06a384a8d2316041a043b24639152c10010ca0066e4370a371d0dc88d2b034c834d81a540d4f034f03538231c2353420d021d9109c084f0248a237814741da402db02a387c7c4928232e22cb432802aa80cdc86e14371237191a560d2e034c0353d182416d879542db83f4c2698ad7cd555a36c28b9aa542ba8200c95e44497a91ac3a6419c50e02073a083d22eec0bbc2f9a0a94d41e6a6aa34e0e26ad429232c100517de8b3f58b40b3e8338a2eec177e05f6458381ce10e728dd6037601cf01cbc18a8468d1c4d512c291b08a1428ad21d41580c5dc10050df88dfb46eb0376c1bfe06f804672119911560454201b0b3a4200a62e008cc8430105d06715a8aa2eec0bbc35181a6d22f9d15d4d41a15dc05741a830be69a89215d069c641ea17deb4e15a79a2ba818b60c5f62b5099a02a5092f85e705f685f5a1300c4fcd2cd949cd15839d43959a5dc3a6da724100517de8729472ba1cb11bac0dde037801ba80e7806fe0388020b9125e8431155889f69a53ad270200c874c474da37581bb60729073d348f859d21ca51cac8dd606ed81d30200cd2121bfeb4af0e03349c699506a95a6290ad8338a1e840f5207b0521b067145dd817780f5207fa07fb83f7d0be885b8039c21ce91bac0ddb037501cf1a634165059d4d2cc6908b15906ed83959a49445811d6c38bd0e30871946eb0376c1bbc06fc038081bb990cc39e9a49438ad0e2c8dd6037601ce00e000e9a65170576080321d311d368dd606ed81ca5a29c1790160e05f6459fa5abc39d416e062b234845a4e0376c1cacd23e0bc80b0716ff0671469301a4433f4376925f48ddb038083a6c62f843ca160e18a84e230a8f53c3054964330bef5a428aac408028bef459fa2cf90b08058518b98c1b859fa2cf90b0cb29e68a210060e02073a074d8ca28879428b868d40f264223017640802b46d03ee2d1b964eab2cb190e8376c125e8498437c09fe05026b13e18acd1ae16ec32455e093293654b345f1a3207dc82f502f590be8896f2b2305d2062b2fad8338a1ce81d36633a16540b7611d98c5c11bb60dda072b0d151a29c41311bb60e5668a73144080332a436e105e11a0f04400222882e82ad095699279119989c813d913dc840044932249d10ac083b1035040045f722678f354100117dcb43a42bc83e685f3c2cda18ec06800b4d040045f72d05d133c04d0079f342386ffa1c051c0c8dd606ed81bc00e920e7a074f32bc85f7a26e822ae09f7427c2306d09dc0c2a645f069005139c109a0ea15141e36ab4636b31b5f0f350f1b8200a2fbd66d83393105d340b03c303ea8144ecbf20df80e06667b0bee458d2508820022fb91a5406d6661709ea19f0215301d7e077a077b81e801f3607d407d701f6813360a2e05138cfe80d201990658d0434033201a4049aa079142a50cfad150c054103dd23e1d0bb232a54817a5f0c8034cf8d1a560d9b036b0be550d3206c906ddb3b286ad01b011404cc7cecec10010932b3c34467811a008d20eab03ba03bd81df6078403c403c5c100e080e049b024e8678c848c18c90266c145c0a2705f72c6550868c7be0ee4899a02a532f099d3b3418200216610850334c420c010680b52901f128314f4820022bf815fe180a59a6213a8084c286e08008bee48298180916340598464722bfc168e334c4213329799a422b5d278437b90df08dd606ed837fc1bf6c87a0bb20be7439c21ce91cec8dd606ed837780dd40dfb037c996282ec326184ef022ec646889f6461f851185f7a2a18492c8f1f42780122009f0853e44df8198860dc1a48200c874c474d23a6d1d3c8dd603760376c0de00dee037e039a80e90323c4703024bd09dc09060663025590b9888aa02f808ce84dd8229c507c1005119c8466445d0217812ac89661257069405dd0c8745872333765f7040159288bef8310053c85f7a321813740506463f2cd1d185c070e484a2957845d8277809080a1e4497a9c10715c100108749830103509de105d0a274a690c8617520c7e8643028790a2089df0c830a2766350dd606ed81ba999dc176590f455506f7437ed7d8419c5153e055015df067145dd817780ed407a903f081fe81fee05f4439c21ce91bac0ddb03750767560cc24996646249e54d6100609dcc81a088cc8c208008499446f0237c91d437692f86cbe208008499447d9213820022fb9211833094846a37290dcc8d2b034c036381b5e0b3642cd22bf815fe060242c7081a820022fb94aa20b3642cd22bf815fe081a42c7018090dac8d2b06db968592a8b2c68200a6d186596cafe0dd48ddf46eb01bc00e920e7b6579059a458d25cc8223017658fe42fb965b832ca46958351c1b1c32e048b921a590d348d2e069b01b380db2cb1e08008927459b2107894dc2fb965ae8d2b06db81b858fbc34a822e432ce436421b250d30069906dd0371d8fc41001166ca56c0b350bba57e90bee46cd81b58652e180a08008bee459b2166915fc0aff657504464b7f2ea70497a63984ab4176020e2c9de16360b1a20bf0400424ca1128112e04a00513b2a8822b0119508bc05a104ab21568179c096e42fb22dec5adc1a40652c6c92364635ea5d4ec48217deb1a8462f830d859fcab1d31ecc6384c3e8bee52a8819210b348dba461d15f2858d0b6682ab0c53118ee6c125d4ebbe21a560dca211b0ddb06ed328998a30615462ba40fe0becb17c17d70401443d0110441742fb91b6e914d4200236dd1b748d2b034c034a81acc04f644f72273cbefc18e8135c447a19beb2730ce10dda0da32c1985f7a19c519540ca7060da197833f47d1cecec608c3b3ac9860dac8d2b06db8c8f8d922c9580c908dbb434c83618c1a4b06882642dd87dd4c95036b412651a9e06ac0250a23dc25f42b3cd924c4b04fb42898d9242b6c39e0463a1a560db7031e0c8f84ef0277d89446cdc338c28dc517c2db80f488b6b02db01e99179c08ab0c842e57923615e4864301c041c5c074404ab21904158c287e163616d2190c0e1e073f16c48380838b812ac8ac6022f051085f7a38781cf422e209f12ea764530718071b81468294c116827642c6c105e206a145c3124480321d311d368e9e46eb0376c0de006fc07030c85424c437fd0e028dd606edb21894db0498870d81d241cf4afae48f6a99a62ee24be20cc16c60ce287064707237580dd80722039c03a6815de910e0be90ddb06ed1b4682b00a7786dba36e91a560698107b0371866bc18e809b40aa7291b0a2763eb0d5f06bd013b0533c2fb90cdc8c1f0c8b0bee58f581dc9632431ec42bb09f010bf005454a1331e063c331e3468f040191d36acf906ed83c194f0cbc3663c00690051727c08307027a8631a31b143480c74c6364a6ca42a282a180ee48eee451726d4821a019211b748698035281b2063220772422406d191dfe86ea46ed22cd90b348dd606ed815f815fc06fc039901ce00e02078142f2017d10b180f0642f60255911ce05c045cb092e85bb0eff98cd0c5c11bb631a8077fa1a404d94a78602a287728200a2fbd1bb40e1e072b039e8183698a3462d82cf90b24062604172211c27d410d0632a9b4646ed2376d8b841dc96322b18f456d31648248215b02494663c352c15158b942dac6312888f05b70eff85b703bfd08028bef58bea376c1bb40e56073d0306d18b6317531470a2e4fdd314f0ce30a2e1753af0c84ab212044174376c090444f2161c0b3e42c9082e895009584960419c50e02073a074d843c917d68bca05e5b14d82c80164418368b0f105d056e0846a372924fa8ea60802887f0222082e86ed839e80e94c50a18368671439e239e91bac0ddb039c01c041d3610f245f5a2f380bcc10f312ad0c770a050ce703b603c3c2b3a97d0231d04014c1e010f8110c20ba17deb13a13f6a19c1167c8b3f43120186460dc5fcc5f7c100110d4086e10350bef4338a32fc197c0c1b4653067e824ca3e7c1dfe07640943040145f7a13c409e0288f18370bef44df026fd7544bbe062408b6b1781111983480c41062348f3e07cfac4147d34100117dcb10a44cf0267c09a004d1075783b9c1eae07ae07a3a3d390ba01b5f456b9b5997d7ac41c144ec3b20fb885d01f7d05d05f5f04014338ab1c859f227ca17d821bf11bf68dd606ed837fc0e0c073403a901ce8223289564483017b031b005f444c3a2f28613819fa0802b01a185c025591bfe87004380a37580dd80ddb06f701bf01c360722039c037dc1cdc0dda024c224bd5f6008eb04750bfd85ff0104404172aa1410bc2f0c186381fa91ef48f8e432e0726c558e335e0ba007be47ef2c2fc61822ee315df30bf185d08c69766017d1364885e0055530828577a141427c410050ce2896f123da376c1c1e0e3f039d03a6c1d4e1119581b8bb25154c0adf1847ab1c84f94090602f60bec1130e85f4437e22f281bac067e439a0c25c117404600417223a9849c2fbd0cc0068e46230b9e85f7a306d0b1492a2163416d25fec2ff8183ca2abc156c2aac42f00c2140fd2b0821ef505d007ef21ef90c908db7436e234ac1a5c0dca0374819d118ecb4ca0932b05342e803b3c1e0c0fde431e019251b6e86dc46dd234ac1a5c069806a781ad01abc06b606cd0128508a205024503213f160bc055c467f1231820022fb9146c2f8557ee217800c2405a9441f02cbc22a813720800849945f723bfc0ec807e9431e019251b6e86dc4695834b81a9e0dca035b01b101b3404a14228828196072af8542f0016a5107c0c260b05055c467f06748200a2fbd0ce285e417c28bb4c552caaac42fa224bd156c068602f601bf11bf486fe46eb01bb01bbc0730039e01c281ccc0e1f05bd02dfd5d56884602c4248d82b482a180a82066a17fa0255948f68ddb0707838fc0e740e9b075384465600a85e417c2817d11ef485ec02e807be9764a2b7c5ff69d9c455783de90f7285d002410bb2c3df4bf505fec2feb47eda17407f741fb10ba03fae1bfe870146eb0376c0df804984475823a820881ee648f6aec946ed82b7c1c1e0e3f039d03a6c1d4e111957ea0bf710ba00f7a57ed07e983df23f795f0a863c02f0019251b6e94890db9067153e5024180bd82fb042fa2261d0df88dfa45e5037580dd8067e42ae238bc0e380e4e039a01bc41c6c08eb0200a2fbd1174046004172bed10cc2053e45cf21a39188e2c9e0a34129644df016f852b441a8200cbc705efcbe9e08008bee42bc815e81f340fc755bb040045f72be295f3a857902bd03e681f8e05984513a55197c9a289c5e1807d1431e019251b76869906ad836191404be411e1e0a274cc90a2705f72a0d54a1285f84f81050415df0f9f03f601f701dfe0a275f072aac42acaa9685f72726c19b6aa8342fc25098338a2b5c159c0a8602a2015045e882f5703ee03bfc55608f7a47c72376c0e020e0f072383a6c12ac848202b082bbd0ab2067e555622f680bc8098743f4a11600c78064946dba573c11740d2b07b3a56b11ade57ea08008bee57a7215e40af40fc702cc2363926cc1b2208008499541aa24f81e1e08070407024d85bbaa6d44f81040145f7a19c50f748f874475840a0205e849846ed81bf11bf4870107078391c1d36111946eb01bb012ac86ea039e01bc4090405610577a15640cfcaaac45ed01790130ead364230022e81354082e44fba455c2b0a4a5a17dc8c96064b833591b8c869806dd0bc301fcc8a272d0b0428020c881a833728ec90ca04ace4ec472720b7411195275a57912284a0d218ec6c92130e909f5d950b7613f72579149d68ddb06ed037ec32c0a46906f7262d088d49d8866dc2dd822328ddb06ed037ec1cac04985777092f865b8275861f4100511d4247b04172255908640dff459d2375816fc8cca18ec341e0ce288eb176da91ed5da68ddb0687038fc2ae425591bfe870046eb01bb00e3c073807372ed1826009be923dc19c511d6055c467502f28be7c9ff8338c1985520415846634aa291794aa5a17de8c37065b0306d19ae8586064f05c28d918d9b824ca31d80c928db7436e236ed1a560d2e034c8353c1b3406e906c3012851a0e8ade464f012b00b84857e0b5306714343034382e0cb0b860dc128812ae06905d430bef430a018604fbc19c55ba88967025b01560156e096a024c21bf11bf48dfb437f237f91bac06ec06ed837780de006ea06f5037fc1cb40730039a01cf00e9806f1038201c981cbc0e6603a301be01cbe073a070f8395c1d2e067e571522ca8144e2e7545b588ce8338ab9b05cca8faa5737217d11a2e9ff61f549b025cab067147fda6c080be88b7a068b89ff572a4b98d16ecaa6a0ff8078603d501f881efe9c9b171b02a18558cae5545c38b9585d3416e44674663c6d342de80b8085c142c3065982002126517dc90a50856812850c908abe045b836dd1b768d2b034c835bc1b360dca06c30286d0ce88ade4328012e819ae85b4461d82e3808582c7e08028bef53fea19781836862e0338218640c34042402cf2b2e84174b7c1360407fc076b01f881efe8fd745138b7880cc80a8605f7a32180b421c9b170803dad5c0688ce432d0198016ee8cd7460da1620193c2e1a32e8840145f7a321816ee88c6445d820b90b120b8645af210910c30196608028c86028404661590e88bf46dba1160119c8430042f034ac16ee8b9e43650366c0b4405ea02d00b6785bd0b7780ff80ffb076b01e180f540faa03f103fa91efe8fd745138b78516d6aad60ba00a86133aa50996eaaa9a8787810010932880e049d03bfd1ddc8a864d952beb5a2b2c4b563a0b56c5b7aadc1047382f2c09309895437e237e91bac06ec039801c100e4c0e6603a302de9245c2dd855400aef566b1a758200a126517de867143fe03fec1dac078603d503ea80fc40fea42e803f5d11ce0498437e237e91bf68dd603760376c0dd4073003a601bc41ccc0746072382de815de8aba16ae81fc10b6c2d7f0417220bc161c0a2702e02170912d605e9064f010910cfc861a0563815880cb28f6b43e5228d8215a133642a081970094284e813e6a451c66bc1094144e067156bd21589591412650f948541032e0b579158e0f6b485684cd9094288ff031e011400c928db7436e234ac1a5c06b906bd037280d6c05364535219d1203e84e911418a2f959106718583817a02e041005170e2c72167c8b49909082d3c0577ab2a508e40498437e237e91bf686fe46eb01bb01bb60dde06f503a3c0e0806f8070f8b4210ce28ac7033f2b4c559fc05e912dd0e4756502376c08e40dfb093108ae12dd0499454d02a7838081f460ca0341e59e08472024c237e90dfc86ec06ef01c101ccc0750070fad078497a1bf11bf48dfb437f237580dd80ddb06ef037a80e080e6603a801be01c8e0e1f168a0aef8473a48b85f7a19c511ce2d0d4346019f90bd2b3d20802ad0745638b289103608a6587b040145f7a19c50cfcacf042f4825b9596204202b2d040142100455c09f0853a198d074c53f523758090806fc125f2cb1060da18800c4a27da080286715655824bd0df88dfa437f237580dd80dde037501cd00e6c074c038201c280e4c0e6603a80387c105c867e467f0b35459900ffb59950b7655510bee463301ff15550acbd45b582ca80c8a8dba434c036985d34b3191f54aaa845bb2cbd85f7ab2b8597a08e702f48b2c418368b2605ed8b9e85e78b2e411ce25ba0860231a12cc08aa165889239195e0b864687a16b058b4457c0cac2e1a163416c616540ba6491906d28200a12104f9420ba13be41520b20306e17dc8c96064b8cd7857f0c278338a1a3164ec10050e4490521c8f04014338ab20c125e86fc46fda37581bb606ea039a01be01c8e0e5f039d020b915de8d1b05cf210c00b222c8745e585f486430231908cc88ab16ef04014242020b90dd48dd746eb01bb01bdc06fc0391037ac09308aef44b302b1d61ecb12858a0b1a60e788e7a473da37581bb606f0037e01c041bbea08e58ac2c3356322b1645878b0ee17deac5b162e8306d0e788dd6037e1a7586530b0a466f4b010501e69d61d2e86f006ff1a75953982bbd11ce0498437e29c715fc412d15fac1005105ca7db5823055e14d52c0b57c70472024c237f90de00e970239012610df886fe46eb037780e780e1f57d708bf118d0ca7586710ef17df10b30dd506ea46efa37580de00e1b03a4ac0c8338a19f911ce074c538204988200a1bb81c3e082e427909f69602042a01a1e97ce074fa1d410ea28dd603760376c1bfe0e8f06fd0a784580c12621bb60e1e073d2c078577a1c891c8e8dd606ed81cf160441ba91bbe8dd603780386c1cf6afae11ceafd60d6206be49290e1e03a52beb8497aa000663c10050e928e9746eb01bc00dd40e8f06ff020b9125e848404838cc786ff2af950de03a5e093086fc437f237f91bac0dde037801cf01c3e0e9705f7a41c44e060cdf44fb2189460dc19c50d18a0860800840145f722fbd0ce288e7024c21bf11bf48dfb437f237580dd80ddb06ef01ba81c5e073c03a601c101c6c0e6603a801be01c8e0e1f072b82bbd15742b3b456b815a40a820a8615c981ff01ff60ed603c301ea81f5407e203e523dfd0ac4067e55ce85f98573e89aa04df826f81836882e461b813c4084a060244fb24cd90c740c5b0324a3f5d0db8a57e46970106126bc13e114de14a217de8b6b155a816d81fae87f042f4025b92bac1569451d2aa845b582fb90a880541054302f2c12dc889f15be0ae01192c0c97066b237190b74069807f3236e8b42c2fb9568c2b7245ff2aee824ca2a780b7407d1431e0192529e4140a0c780649556f8b4f820022fb956d4857902bd02bd855bc2ae21f77040144b72227c0b742b52141a8ad6c105c8b76144da1fa50c7804f0027c226a8a7a4100517de881b02100ad542b163dea2bba851a453784f8820022fbd100e080e13e023bb90ef0860e11472306d18b626d41dff040045f722678133e04d0026883abc1dce0f3e07ab86a74cb7c100117dcab2e44cf0267c09a004d1075783b9c1e7c07aa47ab81eb8dafcac680ff80ffb03c303ea80fc40a271561ab258455896e8338aab3856422ae80cfd05620563894250f948f6b465b813a4c33caaa116d60a27020022fb9561c857902bd02bd81f340fc703f32ae79585291390c7805ba1fcd2aef424ca2a68153c07d6157d0a0c5560205ba0fa31c9b03372327855b607ba452ba26a8e02419c5179e0bce033f21f450ac41c9b07c3a19b919b68cb748a92aeb47878a0d44fdc1fb217dca50942fc2ab3867f1b24956f03eed1796096e444f818f00c928b4e495f06dc82dc01f714aa2166217dc8bef464f019441a1e8c6f05c32192522be0db7460da34ac186e45420ff80ffb03c303ea80fc40a270e4daac683281b2483372336d0ca2aa0e17de8b6b15540aad41fae85b603f822c1c31460b3f4dce2ab785132ab682f40b868cba0f6b85b788c503f849f005506727218be55a60a820a86144da40bc7bd419c50e740e9b087985f48338a1bf11bf6907846eb0376c1a36074c366d0e474392a376c0de00dfb073ba47784b3812d8c4ac2f5c2fa419083474aa391bb60dfb0497a25fc09800aef4c5605f4872381ce815de89860be92a8846eda47b8338a391c1d36749208028431122f0bef4338a19680a941be714f2a1824182c067c076d019e01ff4908c153289f2c7cbc16e82fb410050e448e4746eb0376c0dd40dff06fd81261125e88ea04172120411ce255a17dc85d9151621a504c3e8c3b0324236dd1a560d4f06b78a91d1bb6070107238a93015de8aba02b08158012ac8f6e44ab8286d116e41fa15be2a3b1520212140904a9161bf627f820890701073781ce812ac84b62f9f092f437e237581c5e071c25fd102f42ac0376c0e0209564241024bd0df88dfe46eb01bc00e380e97053d2149466f4a88c506a0fda530fa32d80fec84850497a9d206fdc10010802849945f7215c415cc261f461d832d80c9087f6433a236dd0db88dba4242834ac1a5c06980497a353c1ade0d5e035b01ba41b8c06fc46fd237580dd806ea071781c701c6c053e453d21465146c0556063b8a7b1159c0cce02a2013b809e00f6e44172286d105e081a426e01164140c90ce0943040143372327811d60a574278026f84174a5f10ae20ae614c4a9df824c2a638497c19c553a485de05df0a5184f9607c9530fa32d80fe884850497a9c145cdc100517dea9c644d3013501eac9006474d29f2c0dd8079e471d053c94c68a6c5200c874c474da3a791bac0ddb037801bf01bb40e06024c224bd5000298e536918e40473095693e58987d196c1f2217dca7cb03e52942108028bef4338a30dc196c0fea433a2121419fc092f437e237e91bac06ec0375038bc0e380734039e01d301c6c0a7a429f2306d0cfc8519434502e7910cc0658047597c594009044930fa32d80bb2a53608b0261e17de8671432701ff94f9607cc42ec8987d196c0fef4242824bd2b5c29ea17dc8bef4338aa5490c9c0cf6076f81ff952aa2508424ca2fb91876064846dba34ac1a9e0d6f13e5832d80f988fef4242824bd0df88dd606ff81c7014f48aba02b08158012ac87b844ab8286d116e128613740aaf0a5305dc05dd0a0d43f74a501528c294c130fa32d817543faa17dc85dc05d702ee8506a29420fd50bee43fc22eb80fe88cb6141286748338aa4b9177605de03d481fe10be8873a46ed837ec125ea7cb03e4a1214205e07f447bf22a193b14100517dea90244d3013505228079e5491024bd0dfc8dde070f97d5930fa32e81e9e89060beaa386d1c3e8dd606ef037fc0dfc1a7512ad04a142af10318338aa4110ce88cfe1485014f10ac4067e43a6237591d141c711c768dd606ed81bf051181262125e95ae14f70bef54100a2741dac108c13e581f2951c8092f437e21bf91bac0dde037501cf01c3e28e5530fa30dc18368648433a236dd0db88d2b069701ae40d78051850a328e11faf048507f5232d930fc10010802892f437e237e91bf68dd603760376c0dd40dff038e01cf00de20e47145d825594c3ea82b1465a206908e462f20800840145f722fbd186e0c3a14158306d4aa20598440d215f8084a15e20417213802124100117dc8561029f22bbd138e0aa6033a231dc0c928db7436e236e91a560d2e034c0366c0dac0db6036201ba40d900602461d099cd5056059842cd22069084c92de17dca8984a11269e1f1d0aaf04dd0528861b819211b6e86dc4695834b80d7206bc065ba88e8270082e828c0a0d5443c19c50e020e47074d8a17c33f42fbd196c0674467f0a11d50b6a87f142c892f8200aa1b850ea07c8448381208105c84220239044f4db841005500084840380a20b91bb6042236e106714375237691bac0ddb039101ce00e020e9b033f2a17c0f908bd70483060942fa412080ac4095644b38aef85f7a12610df886fe46eb037780dd4073c070f8306d08028c5f04fba27d9135404e004df86524105c84f00f7304014338a3e390fd484850497a1bf11bac071c072701cd00e98067e45eb81588173c853e44330b278595269e86ed83768cb0441c44fb419c51c8e073a074d82bbd21f817d208008bee461d095440b3088360b3506024d9f06d6824c2a000497c41c466fc987d186e272346ed81be00e022808140781261125e84014d692100510bc048104ab2259846342fbd0df88dfe46eb01bc00e780e974e410bef43752377d1bac06f003a4839ed390412093ee4100509089f7a1a3617ba1bfca7f74378018b01d2e337e11d4126217de86fc46ff237580de0073c074b8306d0c5c337e16ec41320e94272343160cdf8200a1d311d368e9e46eb0376c0de006fc06ed038180930892f44172241808e4255a08028749474b23a5d1bac0dde037801ba80e780e1f06ff020b948f08422093108fe02af181a865ba61f8375237691bac0ddb037e01c040930892f4473824184ab41001093284680234811a8127c077403c201e190f100f17040382038126c093a137b83bfd175e2792453f09e9d151e0778530fa32dd3ca42fb94f28a61f461d819211b6e8dba469581a601af406a506e309be414ce077842a303bb9364886500cdd26eb094e0cdb93b0a40190e988e9b46eb0376c0df8277e4497a9e184c3ea78239390541054301de1205e3bba196e0cb603bc2121478342fb90ee485450e4d819b919b6a762130fa465c36488c3a061d89be436a88cff0324234ac0db88dba469f835bc0d940d9b06d5034b80d3006c406cd2730865b250985f7219211b6e86dc46dd234ac1a5c0698069f835bc0d940d9b06d501b581b9406c406cd01a941b8c0602461b89d144e8c077242a28cdb85bb0376c81fc2dd92a0c2fb918740c3b139b22dd8196c067445eb033f80b68845802332579148d8442e3604255a0ee4a6f905bb09c740ce88cb605eb016d10b62854502d0219b9092485820340016a508b89b6f427f0a1785f7a39e80e940c1b466fa30a866f49c6c33a4375839e42fbd18ec078142f202c1c21e48ddb072b039e82b122cfe0bc80b0702fb21ce10e728dd60376039681cbc49ce086420ba14dc8ace14d7073446eb06fc85f7a91e120e2061a0ce10c5e04df8377937dc1500533c387c4fbc43d02fa42b380ad08ea64dc4a61f531fa15140a8825510324236e90d300d3b058d010e82cd429f836489cae067f819b90dc48d2e035e0148501e42fb90c928db746dd234ac0d3006d6069d818094d92854502a2010e8163456324d9a063a0324a4b011b74843a434c0d3b857f01e050b7491624a128bee42fc06c9136a89cae0695834fc1b360daa131f02fb90c9286dc46dd236ed1a5c0698034c835780d6c06c40364037181ab60d86066da19b918740cb60328016612b188bd60583216d10b62845c42d2053fd0872098e056f21428281419c54cc88a9f02a8015441d7c07a107cf03ebc0fb00fb70577a1a400e448e4746eb0376c0e38073c070f09a144cf2261f431d094d12bf42fbd0a8a05410543099ac0f2487c447bb2306d2b9284f104838a7785f7a30dc1836a66b0d92231dc17dc864946dd21a601b8c0cdb461d094d0ac6415140a820a8603c921f111eec95832b930400424ca2fb94c38844a044b811300ed80eda076f82018080c06901319a17e04c820649436e236e91a5c0698035b01b101b3406c806e3099210ad2140a17dc9b24466da19b90d000c3a05a7926592aca98f036488cff0e4d866e82b4815140a880a86021d234e91a5c0d5e035b263085f7298944c5e942209b827fe4ac212c0495022bf80a8a0a8603b3216e80eaca4581d6f254a0324a36e90d300d3b130f250992840bee82a28151021d496fd1f9406900200297f5163425510846019210b34859846dba1b714b242595441b034ac1a5c081a4365036d81b9406e9042781681187ca53445a3019d1199c05691a0f0bee52e629774318e117212f2819251b6e8dba469581a600dac06c80301216614a688afe02a082a180fbc87c643de216e913cc31d833a495440c90a59542cc236dd168e0d2b036505a0820022fb90b2c0b1b08460192110348db7436e210681a560d2e036b01b680c04863a107b0c27820022fb94aa2108c032422cd90b348db7458d834ac103486d602c00602820022fb94b02863206330319c0c680f5a07ff032390d200db7436e236e91a560d2e034c034a80d6c0d9a03640968c166c859a458d820691074083e0a03040048b9096551e5e85960214017641034a541420c016e8169c1fc60830041a0a03040042cc220d9269c1001163425510324216611b6e883606958934d0d94426a17dca5510324216690db88dba461d255792a5895892bf42c683014100117dc86900324a563125808db7436e236e91a560d2e034c034a80dac06b606e3095ac0c0485802e91040045f7216381874081a466da20e8107c0569140d25594abd0bee43080954459b42fb90c740602436b242286d7c95441634166a1a5c069806df0371819aca28449d30d8e4364234ac0d300dca06dd1080927825348d91a5428467237b91bde8dd60376039681cbc62d6307c2fba207e95e446ed8239c1bb40dfb0fa2a46e824ca1578157604a1427e0114428142fb90d20250942fc0492830d21b244e5706d511a560d4f035a035bc0800849945f7219210db88dba469701a601abc06b6036201b201b8c0cdb4337230e818760cff032801661106c0b06440d21370084c250a480fa912508a250121436912649f2940a0c049b230dad049942588bc7824ca12e422e42fb90ce89b54469581b5841ec060243372452883642fb91b9486e6469581a601b6e06e106d7846d0324c2b68159c056949d10418020d0a06881fa44e4497c33fc3294100117dca4d6420c020d80834064846dba36e91a560698036b01b200b308b1a0301218e8a7a41ad850346641265c45c9364634aa0800864846dba34ac1a540d9b040d210985b341001150c05440d91234ac1a5406b406b782069085004260427816610c908a1b036e213f01a5c0d5e036224ae85f721809160c8c3e4667019d118ec0d0745a30b66925582c1909b8701217dc86100613148d8200a2fbd093086fc46fd237ed1bac06ec06ed81ba80e7806f1071f0391c105c8c1b4577a4564212415140a821e4209d814da0a82336e17de867143260326c2e0c2fbd183689c622af040145f7a17050b8086191241025b9084205aa162d067143430156032cc36780da089de21e48bca0cfd040146ed037ecc73c41c44fbc415424c4259812d6049842fb243d06fdc19c519d40bcf2d671960125f097e12ad096645310dd606f719608af2224bd12ce19604338a1be522168dde0687113e8375037fc806c306d09e420ba13ee927b119d05d202e80f2b847595e582bc815e82cc432d907b42fb90c78148d4324a1848229a36de17dc8c96064b833690d204a7208008499450321401089413f236c60aef4bef21c9111760dde45330738481b234e88c7049183801974882625a98477e0ddb06ed038780e620e67073d019c547b62407033f22b1c15dea41d1210a1ce51cec86ec06ef038f80df2055c44b508ce82fb22fad096c0bda47b9169d02ac0255922160dff4b4b023391bac0b7a06f301ce00bec840145f7a1790115e881f041f81084084005c2432c15968200a19c547ea17d511a7017d91a1c233045e782bbd1bfe8dd606f3037b808cc88ce4287061f0457c17980bec8738473b237581bbc0dff037c81199119c845e2365040145f7a32180ae20692080323a69331886ec04d30269c0c1007160743972391db095691ea25f54469c1b6742fb237b920c08cc20ce2867e456382bbd0ab4110b0bea9b6786ed83878beac19c50cfc8ac705eb82bbd17d6855a039c2442c1bac046646ff99dc83a623a791bac06f006f701ce01c0c40f2175e3f6e175e1e521bfe855c46eb071e85d787dc85f728eb40cdc8cdb4328914991d58bee85d787ea83148313c301487f43b942b790ce886500ca4a19b10a5c14621c365f56462222f0472b0c7702812140109b210ce08a50c7f0b5d040145f7a2bdc0af85ade409423484d92216d816dc12320200212650d380d4706b581b000dc2066e466da1944154e237a11b7211a008d20807040701dc9411e849244d588768200212650894089703ac01d880ec8876644ffa8c5913540ddb36e1049945f728cb10ce88dcb4373237391b9e9fe3069701a600d320d360367036bc1b2e06aa030121680231c0c3a056f26de112f604bc16d506980354918e820024ac1124c9b7d446f9773839c239d91bac0dde06ff81be4cba43d981e6e8d12160e05e416b52331464f048c51a560db7032422db80b6c0f6743da22ebc160e05e4082624a4d2d628ddb02c892de839c05f6891b066e8338a2f3c1a1c1b6312ad0f2703c7046c40f28923206db81b840c90866e464f02ebc0b6c104c47952376c0bc80b070949a1cc41cce0b7f518716b1837c067791156233a0cdc91ac1b8d050808cb84929186c16445bd4100517de89ea1180a2bdc0af80762077d85ae0793c1ae40d7806c245d504005178a1024100c040603ab255dd45f08a7e1a568a720ca0066e46e32371d0d30069906dd229e9170a19400cdc8dc6434c036e818ee191a0932918e056f22aec157c05180250a2378290c137860dc8a9023620bef516581e380f2892314695836dc175e06484826216d81bb60f2a472b039e836e08b070c518306d0c2c2cfe2aeea2c44328819b91b8c869806dd11c0891b0336d24628d2b034e035581b4e0db703242100117dc85b602f102a9c0ce88dcb43732373d1a5c0698069b01b381b5e06aa0301246381874140b4fe88816d11bc084e092304004403820380ee492aa4919229c88cc01a7843b41a701b6e119810ed06f908cd04b40c8408ce820022fb9133c099f0268013441d5e0ee73681040144fba27d90840407617de8c86060da18c50e788dd60e7d0a8619b70bee436b01368301412651536049c024f02638c2c412650a9c14621e4e84462f7b05bc0b9114e00c8d040045f728125446a8761077d03f1c08100bfa113522b6cab44899c151c1f161cec2fae447e2259033721b851b8c8d2b034c0357c0d8409ea02762152015761f1c1eef09ea44a51c4d46f7a45090dd80bce04559b2b82a403ddd0ca02242455d8892019b68dc6434c01b08f8e429980ce88dca46958351c0d8081d209d886b0469711aa85130145009d8a0720358215200cdc8d2e07bba372c93a42fb94338066e4370a1b891b8c8dc74372234ac1a5c0698034c834d81a540d3f06a78357c0d7206ca06cd836a80dac0dca06ab81ad80d7806da0361036e80d3c0d4e110721db01e1e05fc0acea4638144c051440e521f110fc887f40a3022080fed220685130145102a4100143fc205f502a2660d11be15174427881a90a5a15a82002126508d0046909230ad610fa2823c0ef085461ddd051808c7214810a14100109328bee50d0086ed139c061e02748275843ae21e5456b208a82002126543b6081a50dfa106409228530047b849e456f480b90ce89031452d1996820022b6c0ad421ce4403080b90a408a5e102d89268200212651034a1bf420c8124511ee047e0250a11703fa2867445eb01a082b361916093292b04493211b893742fb90c04a1b545130145015b681ca080089ea10d50463840e484e809e5a545d106c0c27431c0674820021018405c84ec455d855dd0ce8903145550123852341001093284680235203d820021265193c0a271074285b108d00469023501dd01df60f0f10b903bb90a8c077844e7085d009248439077fa2dd841ec8d2b06db81b8431740f0645d5882f517dc86e6434c036bc0c04860e060f819252b2005b60f030d474695a0f6832808128147e8ad60248a48c86a3c1001427621654acea83cd1b74884f2b31040050a0085084296215a48c721aa5309286980427821b8bdf4100142aa884f042b05f5c4f7485451a5606b20c3510338200234a81abe081a44eda21b8aa2c100117dc8c3b09250273c19b6881a46e3a21b8c1ec3ae90a8c3ade17dc86500328882d031922fba09cc09ce1079810010932a129456b01318098a20f6469581ac82066886e084ea1128112e0d6b13ff0400424ca2fb94218844a044b82018126e2115066da29980a6220f646958351c0d800491456f24ae80d02632617dc86e14371234ac1a5c06d6035b01809183e14060800a103066da1b851b8e8d2b034c834a81ace83aa08008a660298883d91a560d4703600249915bc886e0340820692fa219d217dc86d606e51f1e820021db02b3a8db746dd234ac0d300d2a06b30206910dc40ce4178202e102fa80f041c485480f810bee506d246391a9e8d2b03708336d18767c9608008bee5062230ec14cc20cf48cb813a02a8a93cb420c8491820022fb940d48c9f060f819d124028dcb4427834b80d6013b219b686e146e3234ac0d300dca06dd04f3033a42fb90ca00651104388128411a20ab1059a30ec91bc100117dc860246d7234b80d6009da442794cc820022fb90ad00ad61047882611a5606e1066da30ec0c048dae46d7a34b80d3006b0035482769080c463a0800849946a78357c231c8896044b810182564275e0800a08c09331fe30ce9046802350a3f88c721128112e27fe0ed80f0f0acea2a381b6e8dba46dda3e591a560698034c8353c0d4a0dc606c30463819b68531053302b790a3c1246080086e14372234ac1a6c0d5f06a7081302764100117dc8c3b0533018090dac8dae4695834b81a8e06b040bb0a8e02a407b982762213c493410010932881a443b2225808980b6e16cd04004370a1b911a560d3606af8353813ae884f042b092689190d7782002126540768817023503c3c407c203c454701de13fc641ba332c80f2330605481ddd0400424ca7f41102c0896022601db0100c0406049b824ec3fb4a02d02a40eb785f727f5c3fb01fe3033a266590ca00aaa033721b850dc48dc646e3a1b911a560d2e034c01a641a6c0d7a03628366c1b5406d6035101af00da806e90361036e80d3c0d4e052327fd5159e2005432e032dc17ac1ffe0c050536423f02f584000864416cf12b742db064585f7217e00c7012c84a4624add15fc05a5058f85b28ff7a18e020d892c84a462169495bc2fb90c048cb70ff282b7914b60926432424a69165c21da0ad0091a0a6d0bee46e521b991a5606980370836bc0cdc9eac19b70a8e1d7510b31bff051413d706b246b3a34ac0d320dca06e398e08f94040085f7227a8151c05480f95a7d803f7407b947bb828bd0d7286ba46bb234ac0d300699037081b980db0066e466da32dcf8f412653ecc118e0fd4a1470146e05540337212850dc286e44695834d80d720d4e028c223dc248c7e840a3086b9435d234ac0d3006e1037318e082002126517dc9f6c4695835e80dac0dca033a219400cdc86e246e32371d0dc88d2e034c01a641a6c06a2035e01b500dd206c206dd01a780d920d4e05232237811be04a142af023dc206285364493232dc3ee6857902bd0102010ec859845b78191095bc2fb90c048638096425231256e85a50c8b0d470370819b919b68a3b052f849186a7a1aa91a560d3603708373cc7042fb917fc0c660633817f01f2c87c04fa907d5515b61271231d1f4142970297cfa8415a80a3849c23e988a3b033727d286e3412450d4a869803610289c56f461cd0bd84bea0df2910b46ef02f2889f4336d0dc28dc6469581a601a540d3f06bd01b141b360daa06dd05675144c0acf029b223dc11f4047e0dbea2f5808b87caa144e7c7622e40b1f16d5046e025921060493c2fb90d5286aa434c034d81b5e0dcf08b086028f8d9f1085538ade8acea3e590f808db7436e234ac1a5c1da4435e0155011bc28fe08008bee4f6da34ac1a540d4f06bd01b581b94118e033a266580f728f770ed222ab83dd60602465b8336d14d686e246e321b9111f40d2e034c034d810348d5706dd0353808dc0927420c012c90d04191a08008499464f818e00cdc92c84a4621b89254085a504af034b8256086c408b9020d82c0c351c1aee06c006db81b780dc2066e466da7b4519fe47f20932867446e5a1b991b9c8dcf469701a600d320d3606bd81b381a5e06ba06d78365c0d54118e0f58079dc09429eb603dca79e50aa808de08050ade89d922aec0a641eaa0248a23783d8c2fb91e8c0f3a43cf21944196e180a0800849945f7279dc094289570f3ca62e8196e1e8e056f214c809228926420c823780868065243df21ef01eee0c1f040d21925084a0b6b094a816d87bdc126517dc9d87025701ef01eee09274301210d022e40c1f07bd21925175e0b76081fa16d81bb60f7b46ed04508e26c6de10aa81ee609328bee4c2581f140f7286510301230e80c908aa7056f225ec0978566e0800849945f721338133e04d0026883abc1dce07a207ab81010101e0bf705fd8767912ae1e534547015201e76879c4ccb1e288eec078a80f388a270f2227909154c067446e5234ac1a7c0d6b04ffa14010c78114a1e6c8aa73c031e2d0577a1c891bac0e2f038e014640ce8849946e52372d1b9e8d2b0697034d80dc20d7b03550336d0942865a38cb049942b0078a079dc1560144e78860ce88dcb46e7a34b81a6c0d7b03551da18200a12653bfe1e01079b219d13a048dca46e5a373d08680d2b0697034d80d8006e106bd81aa819b6918e0250a196815bc984b055d03ced15de9b8e427701c89137409be3bc1192c08c7140f82b301005093286744e81237291b968dcf421a034ac1a5c0d36037081ae01af606aa066da128513f6065a0c2583ced25e28a17079b26a8009dc1b8e4577a26f80e448dd6037501c441c56071c0417227e832f814fa19fc199603ce215600aac049945f7a19c5144e1da6079da76ac3a448d2b06a7835f8231c04a14ed682b7915740abe0577a3cd90e4484ee06eb01c441c56073c03a6019f93b6489ba04df827e818368640143f1b8e421a073a00cdc8c9e3b591d4e0d8308ef14af0671438d251191bac05622f851da446959d22824ca353c1af4184b09430722481b1d9d85139d94885e04018338a391c1d361b5b15df0718071d8146429e41c88577c75ad3ada1d88456b019d11b9e8a8e02a4034d81e76879c43551d878ebf0674824ca1550246284a14695823dc1a8e06e10a778491824ca37291b968dcf4695834b81a6c0d7706bd81aa8151c0548079da1e7130960a3f446f04a18ccb015203ce412653a0e0f364abba10d0382a1d21467f066580f389c404eaba1598155c0d060340849c40cdc84a14ca306e185b5844651bb60e1e03988399c1cf41d4c4371234b80d6c61060cdc8cdb464f033fc3a448d2b06a7836fc231c1d31428021ad91adc8d2e034c01b0415bc8abb065da2e1c16f41d0945f7a179016fe85c142c415cb8338a72280f4a913402f2025590bec8738473ba37580de0074c0392819f90ac82bbe1ad661063258123148c7034ac0dbc06e103372710116d61d160e1b065282b3019d11b9686e6469701a600d701020422c06dbd08cc8b6f08a107a583d2a2dbcdb7c1420398e9c15421a073bc0ce88dca46e5a373d1a560d2e069b0351c0dc20d7b0355019b919b6918e39510ade46c321a641b7619223646353e39aa1cae0daa234ac1a9e118e0e699841824ca37190dc892b0434c034d811b606c206a702b79124c8aba04bb82bbd288c0abf4391214a10a58605e16dc088f1e8f049946b5a1ad91a560d2e06bf01a900d8206e2049322b793960336e39588cfe0e590446522160ddb06ed031dc397285b603d2a2db81e8e888f389b1cae0324a36e90d300dc60337233fca46c2dac395c71720a640977157f0d060340929d8e5022a9839468b6b3649049949a7824990942984b26a31c5203d2a16d8e2a4720c393a992c231d1c5d39350cdb48a50648824ca71480f4a9c8c0918a34ac1a8e06c003708249915bc8cdb44bb814c8dbc410d038b28b6f0db7a5a980d300aef436102ae856f42b7c38ba111946ed81c601c76192c08c7048c809328d4706bb81b000dc20ade43372336d0cb4067446e5a34b81af61c61421a0718c0f388519051fa23780942984b0e208f3b82ac8442ce2241265269e092644bb84a185b59c5b863b948d8e02016e83d2c44651bb60dda0e2707148e09418f0e06c2f282fb444d012ac8ac6089418ae85531c4c8df504018e0201e95228405e402fb21ce11bac0dff32e90d6b04ffa227c467413b829e43cd936ae118e0e1822a9838261c3603ce2156422166e5e332c12314a07a34ac11bc0d77147f1c2942dd01e9538180aef432422ae8e08c1265382007a5489a0255912de11280250a2fad15560e774a46a1bc018ee07250918a2bbd1a560aba03600ade8db48700d0b741c100f4b11af142f1c04431e01558246619260932872246eb037fc12ac896f0250a2aac0c78523608029bd84cef2376c1bb40e1e038c038ec1cf41bef4563025591bfe8dd606f701199119c88bb0287061f041746f99376a8aa60a46a31dcd9241199119c88bb2af11b231b950bef43ce21464332c0ba707a726b781e7684ee027c227d90a78861603100c1b879b26d5c231c1bd003ce22ebc1e8e990423311b9b0ddaa2ae83778896f04ab237fd1bac0dee02332233908b0089f050b235bd0d708d2b0697035ac1b9657ce093284a145558523515bc8c77091906c08200a2fbd15de944603912391d0e488dd606ed837780dd40dff039e038780df209564233223391174082e4210020fc22ae09f7452ba30a860dc2a98291a8c7708d89b6a84672227c13fe8d6b435b234ac1a5c0dca036e136285f7a2bbd288c07224723a37581bb60e2f039e0387809f0915704fba13b81836851a06150529824ca1b8525608d2b046f182e833a237291b968d2b069701b001afe0abf15bd1b6c17df0d3b06b3027ac43b438781cf4562e175e3d1e175e650e0bc82faa080284664c4b022ec41742b1808bc0aef4c5504668da80111833800a2736b50ab60cfd0a2e0cb7a1764d7f4353d32588d2b06db81b840c928cff0cdd1b3f42bb040190e988e9b46eb0376c0df80dda0da1a1005110e087e105d1a9542f90289c350665be145c6cee1a560c7706db86498d9a83cd9144c044632df0e9b0ae890f282231b2c8375237691bac0ddb0391043c9096c2bbe331e359a0bb26caa0e0825ba36508b6b35350a270d9081e71332c12314695836dc324419c511cc0558024c21bf11bf48dfb46eb01bb01bb6074c03a80391c15de9b11456390b18338a2bbd158e067e45e7848c51a560db70370819250cdc8c6f064f0d0f835b24190324c19c5096c0ab70b4585f48d5986b440f3899960d6e824bd0df88dfa46fda37580dd80ddb06ff838bc0e380e3e072381ce812ac8519056302bbd35c40f4e42f6017d1179409fb0ab91ade079da29e90cb448de246c62ea0802847a0d420637c12ac8dff4380a37581bb606fc06ed0419c24c410053588847a0d420637c12ac8dff4380a37581bb606fc06ed040a424c419c5125e86fc46fda37581bb60dff038301d301c8e0956456302bbd0ab2067e45ed011784c3c2a180a82079c479da13b82094856008140376c0e02071207170391c12ac8aef424104571117c56b21bb61c06157405600c660f3b854301e710ab0680e353019c0352104a20c168578c0802892f424c26a1008e420ba0802911946ed837681bf6092f424c26a10105c847403ce22a18ce4c241ccdac19c533f484a20d3a22e7c34ea86fc46fda37581bb6074c0723843c9200c695211ce1262331a06714d1c81e71150c1a644cdd81764125e86fc46fda37581bb6074c07238695087946948348a05d90200a19c5305a092f441721bf11bf6847206eb0376c312a874c0723812d8179e44320802867145d7061cc105c8472024c262550df8907845e78375817ae5f0a080285d90c16820b908e404984c4aa1bf1096c0dd60c44037d848bc23980ab01a030d0a868a108f41a2e0577a391d1bb60dfb33bf0aba02b003ced30c28a6745d719938338a676d12568ddb037e237e90e0a0e47074d837580dd80aef471782b1c0ac0067e428d02f3c2bba25ba0ce299bb0495a1bf11bf68dd606ed81cd80e980e47039d02bbd158e067e45e782fa90bec8bae0bdd0541079da158015de8e4746ed837ec205e85dc32f719c00cd68673133bc8ddb06ed037ec33c499ba445d82eb808cc8f4e46f7267591bac054106ff81c180e980f3b44ab21580120e58820802882e423a0176424c41be00e025b6608bc255a08028dda06fd820b908e824ae336208bb0233237b91bac0dff038301d3012ac8ac62c41079c4543017640802911946ed837681bf6092f424c223a8337620ba200c8e9e43780381831e0255a090866ca22328ddb06fd840bc125e8f3b4242015041e9c847a048398dc8577a156433f41005173e111946ed837681bf60e560497a126120ce84014240810c80908095647a7237fd0ba00dd607a3a1ce016748b7e0bed06500ca4a660433743d391af49147317506c8434c036e8324440190e988e9b474f237581bb606f006f7037681c0c65d20cdc85224371234b835e410050862085e0a23085e143d0a8602a081e711e7688e60ae4a241c495c100508cc88ce445d81178aefc3cd931f48b6b0cada40190e988e9b46eb0376c1bdc06fc06ed06510125e84984200a1199119c885e041f882e8ca2a25bc3288194a04ab244651bfe870046ed837580dd80dfb06f7037ac125e8401489d0466847395e4854301940155414821a56641a328485dc05b70f47824ca64a4325804a144ab844651bb60dfb0497a126108f408db033a237291b968d2b0697035dc1af61099079da40bcc85c1aa91a6c0dcf0ce9192003ce2649511cc579222328ddb06fd823ac24c41780683c1265150c06500555014811aee8d2b06a7835e809428957088ca376c1bf6092f424c211e8321a8abb14cf0f3b4475104483ce22a180aa828fe0df295860bed0d6f045b902086dba1b711a560d2e06b7837280d780a1742b3049d0290419211b6e86dc4695834b81ade0dca035b0285d0acc610a0802900643a623a6d1bac0ddb037e037680bb2092f424c21204833c1005125e849842409029893a066e8483012081e9c8f3b4c5d21970228c29ae0ce2897f02b2024bd0df88dfb46eb0376c0e98073a033f22f282fa462e90cb818240dc30674485b060285f7234a90d348d2b069b036381b6e06d902cc219250c20180a084a20ba09dc287e0a82065c19b7045402d7249c8467416842d7444651bb60dfb0497a130012fe0beb4577a39dd0de01c960e488dde0df30bef459fa628c0c28306e09802fae17de8b3a43108b3f86e3866e8375237691bac0ddb037e01ce00e0204984c1285f6845388ce824c244e4879419c51bfe870046eb01bb00e440738039082bbd17d68d1b0acb06714239012610df88dfb46eb0376c0e980e470aea10f282788575c4fb4108027c41ba91bb48dd606ed837b80e0208ce445509568338a376925f48ddb05eb81c041d3610f24ae889568b5484008200210e0c1ac336d0dc28d2b035c835e8145e14d20802982d0417211d0300c8498437e237581bfe564609328a9a03480ade8394a39591cae8dd606ed837780e78074c039d03a58bfc423dc0abc299e1a9e86a9469581a600d640daf0bf409ee833a231dc28042fb90c3813b20c744542229027ba17de8ddf4c11a1bc00c5c062c073d8c1b821b081a82ab0ade82002206910ec8d2a4695869c86a784a18375237691bac0ddb037e01c0421e48498425a095688a2853483752376925f48dd606ed81d241d36165621e5095b0a0506b906bd028bc533c14691bac38be14561eda08008dae436c21b651a5c0699069b035ec1aec069a301317f10801081a4517823e8533c43c90bec8ddb039c21ce50e300dd60376014681bfe07040aee8255908ec25ba17de8bb702fb22fad2cac862c03170c1b86950569040d413d908008bee4272842580c04959910350bee431417c6836b236bd1a56069806db81b98249642ea09ac206a15de87224392237581bbc15e2037c88ce86b3a5d5c4934100517de84d204d304f8884d86e689588d4f82f705f48338a1ba91bb48dd606ed83a7c1d3650422d5e43ca0c54180a105c84e214af0ddb1d37074c0cfd0bba05db879485170aef8697881a8200a2fbd0af00af702be030680ec40efb03d103e6c1f3c0fc647e503f2c1f9e07e802080209c0c080c0f0b4503c9d2e8e86940517179d8338a255909840bda0463a19f90bcc22be0bb05e6a1bdc0e1b2e0f06714643041312d4c0ddb071b81d282f020aef42ac01564221604664bb805d6d09840beb439c237581d0c074c03a9019080cfc8cbe0d1d0adf02b105dec2ab6865405e510e08338a5d58119c896604b585dc90bec86542ad508f610350cde429c052a822f05aad0ce28dff4380238191bac06ec037801c881bee0e3a074f02bbd0ab2067e465f05d70091404ee0a7d05d62d2d0956438021bb01bd622fe0d321a9a0ce28dee437ca37581bbc074c0392039d815de8562033f22f3c0bb017da09dc287a1636206a0d200545051705c7d0ae20692080321d311d34874e474f237580dd80dde0378037b80e520deb038b03a1c1c4c0e060233223392e44172904ab211781ecc8a262d710c860251022a813f408bf42770190450fc313818ac0b3b1f750bee4b8203d99144c16b84627031580c520c4f07dd21809167686d646d7a39590e588d2b034c0376c0de00d6b037301be00e2008ce44fba227cafa419c5190c0560027705b85094405580577a1c891c8e87244392a5a991bac0ddb06ef01bc00e220e2b039b038781cfc06f9073b827d909f088ce4318a26e812d60bab04fd02fa9143e8d1a0bdd16d70577a1c890e488dd606ef037fc0df20956422f04668b66a117808cc8dee437c237581bb607110715838788ae4321812ac96c346ffa5a591bac0bab070d81cf80c6227da12ac8dff4380237580dd80e1b06fb838e809f0848a05238a778b5703ee9175e5ac6119c927216b705ee17d508ab16b7104c459d2376c72b417482d2e924a22e50a2b0ae784668437021a82494206a0e4487244392a37581bbc06f006ff81be41cee40f20944045e023321be522168dde2c3315771ecd067146ffa38191bac06f0039101ce01d3c0aef45f5a156417ae19fa145c5a120930892f447315d085b7818f0324c32182bcc15f0444f85945090a048207dfa25591bfe8e0646eb01bc01bcc0dee070d81c880e52073e03a483a7808cc9006022c01a402ccc15e442ee02ee82cc23eea190c092a059d03ee92cc006312c7b165b0577a556d14ec065419bd067142ac8293c0cfc8cbe19bd067143382337d0d0a0d170cfd06900af2a321811b6163046eb037981bdc06fc070d81cf808cc892f422c0177017740bae07dd218c41f7e8c5604fba26e8115e8b6e02c60289c0b44119846dba34ac0d940d9b212f0dff038301c700e9809564803025bc0ac216204261056990bb80bba07dd22db818ac585e0ce2846644c3a1be517b40dde033f21c900ab22bbe09328458022f013081ecc8a2608568466109428db7436e234ac1a5c0d6f06e50355c0d6c15f946ed8391c0e740aef45f522a980a4805e00259229dd0ad009c714370c86070f039f80c6209f744d50407c33a41a601b8c336e119c8dee437c237581bb60dff06fd82559090408eb125708e602ec8126122724132080286ea06ff820b9114c255a08028dd7071b020b90840083f0a51062014f70cae063d0d0f85e782bbd0ac419fa179e19fa0904255a08bc056004ab21560577c306d149c455e08028bef4643037681bf60e1e071b839f8105c89be023a027dd22ae04f84495a18c50a720c2a14ad0401446b0235c092c8a2e06fda376c0df0233a0a9443b60df88dd60e3904014814024bd09f086fc44df1093883c092f8acf0400820022fb91ade06d60301218d024f4286a17dc8c660c8d0b6a42db05a0826c09ee84f721a606b34455c60dc1001124c89274940158185e58956858381790267a847825db11210c9309f748ab8317c60dc2ebc161c2cea1bbc39da1856306e179c450a09e009bf09f1127c1035040143a623a6d1bac0ddb06f703768119c8454105d0400424ca55310ad015530ab422058112c089703b604ac91a5606e1256910b40cfd0c5b1837118e46a7a1aa91a560d3606db81b841b9e066e45f72191918cc460a0bd8255a0ce2856102b1025590cfc8e0643780e9e86eb074c820022fb9133e04d007578463921701aa208008bee4aa2a1010101e0bf705fd94b085f7254782a5215330a8ba18d00bf205fc03232537d1b6e8dba469581a600d4a09264493a11b8a6e4100109328896044b81db0100c04060994052c1229649760800849945f7231982a2e8896044b82018080c1328092f14b0820022fb90af20405020402fd817f450020932919704932249d29fc846e046f0256c095c13280a83254291a56541e0dc2066e467f934f86e5124b832321b711b748d2e034c0357822a804dc29e904004a76a53c029e2140b033a2535d28068837041d828190c8c90640d6d0556247109fe29dd051e0cdd140b249714dd4a740502c29bc06e123070bee4683053711a5606de0370819b90a3c0c1f0ca514cc27970d2b29b91202024ca353c1ade04a1455f1214833721b850dc48dc64695834b80d300d4f037481b0824c62b7a08008bee44078102029788c660323236dd1b748d2b034c036fc0d4a0dc6049324a0066dc2fb90c049197036b236b9124c8d2b0697023ec11f406e10370127f820022fb9290885790a5284f2d133e04d007ab850e5287c52860800849945f7210289fd4100117dc93cb44cf0267c09a00f570a1ca5121292a066e467f93508370a1b891a560d2e06e501b100ce88c76160d14470c93066e4370a1b891a560d2e06e501ba41a0e19d20800849945f725001133c099f026803abc0eb20eea079f81e880f5007aa47ab81eb01ebc1439424d050f8281c8abb0a34234ac1a8e0d6b0493a256c803c12651a8c0dca033a251240cdc86e2437224ac11a5c0d36046d825780dd20d4e0683a249918ec048043d2a2e1c0bc8144e099983d1d0b70512e16d6144b095e8f4785d782c1c96e433fc0c8c92660db9071a471b237580dd80dff03a60391820f4499e0932856602570249d283c351e0932942b033721b850dc88d2b069b0353c1ade0d4e0250a2499157c0976142d04994a110249d1a8e8d2b06a7835bc09428abe142f14030a07a159828388d2b06b78a17824ca351c124c867446e5a373d1a5c0d36035c01aa8142c897609430d0f0cfd140b0ce90ade450ba46b8360412651b948dcf4695834d80d8006aa272f0abe09430681032804e78238c100109328bee499d84fad102c076c049b81809232e06d646d7a249d1a560698035081b840dcc066e433a21940238c100109328bee49e5a15e82788859946c72363d0d9086c94695834b80d30069906a7836fc1b7c0dba03530371c124c8927466da19b9279c04a1447b811f065dc23780ca48cff0c8d040045f7220691a54916f4695831988fe4100117dc8578057b03b180efc07ce03f001f891f8e07e407e701f7126d49394464f04ead27624d4215562b7a19fe0baf08f6a236c267a05b61f77049949caa1a040ca0139e02388249d1a8e86a5469581a601a9e06c2272f04994350a1a891a560d2e06a781b0409428abe15bd135d09330499433721b850dc48dc6437224ac11a560d2e034c034d811b60d4606a7835bc1b9406e90361036e81a9c092649bc81285157c0976056f2468432341265093404ae04af02b79175e0abb033a212011a0e8b87063b03eed160e05e425b91361033721b851b8c8d2b034c037281b74124b0c930499464f04d2c26a0123146958351c0dc20926466da19d11b9e8d3603550128511ee047c25e3123206a381b78124e88de0ca50680067f81925175e06dc46dd234b80d300d9a035281698124e8fbb446d82c1c0bc84b3e16d61329099984cd926681f8a080090b010350b760fb90bee459b24b011b1c86c94633034ac0d320dca06e39183895e92c485f7217e00bf205fa05fb02fdc2554118108b782499124e9311447d823e825fa92f4033721b850dc48d2b0697037280dd245e208008499440d224dc260e865108b0a11c51b948d2b0d43066e4370a37191a56069806e5036e80ce886380c8d051914f504004203023d896141ba91bb48dd606ed81ce01d3641ca193e12cb066da19d119768dcb469706e08200a2fbd21e48ddb06ed039580e620e67073d020b916fe8c1b421f02de9164c2cea0e620e67229f12d6083d043c91bb60731073392d086ffa1c051bac0ddb039901cc416f41702170c928543992418083d437190d300dba237f066e4613a1b891a5c1b6a0ec88b761dad049948d484a1859b24480324c34b86cd42db823309120166d06a10370846f8337411c5178c0aaa1a0f125d237b10b60ce90d6f14350d2b1b6f06e14372234ac1a6c0d4f06a712a182002126508d00469049f83c3c1e2c48f22316119708c7092785f7218440c20066e48a5064986c38b06866da30f90dc28d2b1b6d09be084905e405d38100521e48ddb06ed020b908a808ce46f721be51bac0dde03a6039d887841bb06fbc43c9170c8ddb1ccf052614f706520cdd08fa24fd0cbb19b708fb19770d2b1a8f08df0ca510e10df1042a142f0aab094308ce44b7237bd0dd81c120ca019d20b422d6a21fa37be2404353e0c8c914a0cdd08f709430ddb1bb50499435403578094288de09b9100615df0d2e24c90b060b3106b60a010499455f015980942895e1a0f125205f72336d0cdc8c3b0286235bd0d708d2b0697047f11b96460a0dc28dc6469581a601b940dba0323231dc33a434a91a5e8d2b034c01b8423f886e623070bee464b03c580cdc91724370a34ac6954465c249446384934206911ec12862466191a19b686744370a34ac6e5436dd1a560dca0ce9049945f7231980c68076c0787817e40f6c864646dba1b711b748d2b069701a601a540d4f06b781b100d4a06c808b904638124c892748d00128512ee09761435081a423e011b8250c100117dc8c1f030881848240611720900a47ec1034885702cca458c364434a91a5647f223f88d2b06a78463822c8249a1b6e191a23d811ef08fb234ac1b1c45ce09328d4f08c70128512ee0ade48cd86c28263011b822c8249e15ac11e905b706498200236dd0db88dba4695834b80d3006b4035b01a9409f80927441b8501824ca2fb90c0486d646d7a1b651a560698069b0351c0d800d8706c701b780dc206a9034d019b9231c117204932249d234004a144bb82b790d02051e0ca5063a0c8d116517dd065108e30bee450d235bd0d708d2b0697036dc0dc20dae22cf066e460f860284558956833a246b46e5436dd1a5635be1a5646660d300dba23310dcb0ce90bee46a7a1aa51a56069806db81b841b5e459e13fc286a0800846e040d22c1810ae16660d3006c822e70db705b7064886a3a1a951a9c8d2b034c034d81b940dba03721184824ca1318098a12861a9e86aa4695834d81b6e06e106e7819190cdc8cff0ce90bee46a3a453517dc8d4e48b2234d8183e06e40cdd04994257025780ce88c9f221b0b6e166d04004435821bc40d42fb91a54869a4695834d81b6e06e1036c819b90c048c1f0c8d06a5434c036e83234327c33a41a606d7c2fbd185e06191a1f04f8450f2281c4fd4138809c2157217de89f7431104f88200234bc1acc1096103506d60c050b7a16ff09fa143f0602469586d683232446c6e3432d830141a646b3c34ac370c1b851a5635ea0ce28c86216506f94885a37780bcc0e760bed0ddb0380895684bf08c7842f08bf86ed8dfb85f7a1880187e1a3a085c119a0ce28dff4703237580de00722039c03a7815de85f645f5a179887e4261821f68aef42f301c950bec86f01cef059a46dd21a60364427b90c928d66434c0dba883009568338a1c041c8e073a074d843c912ac8beb44c302f6815de8d0e0cfd06381a0f110015df067146f721be51bac0dde06ff81d301cec0956433f22f685f5c2b1c33f417d921722d6e0dd8397a1a3619fa0ce28bda04c3019f915de874c46eb072286ed873a85ed067e839d03a6c200c17da19bc86200ce1040145f7a13480eb40eeb03d081ea40f1c8a2e02230413109f08ddb1c3d040145f7a17d90e708739439d237580dd80ddb039e039980e940670466f2188018368af7057d8b7f824ca257c0960341e1576054014d5040145f7a1d251d2c8dd606ef01ba80e780e1f060da41c409e209f6443d8110841744234324c425472f434b80d70285e1b5e86980dcd074c46eb073883420c7f867f067e85f7234a92154423217dc8d4f4843234ac18cc40d617de8614061706708362a1b191a560d2e06db8372c848c24180ac8261e08009005093306981a5f0b470b410abb02a08a6782d00b66827204f68376073983760e3686eb01ba841742fb9191c864846330347c33a434a91a5e8d2b034c036dc0dcc42021a9e86aa4695834d81b6e0dcf033a2347c324412651f5c128609328faa094304c904cb8956837e237ed1bac0ddb03a601ce8200c2fae17de8c5e062d0c1b824ca24fc33a4347c0c701926125e84984242023a8417436dd1a56366e1a5c1b72119c895646f7237586ffc1809103486d9469b069a8200a2fbd09e406220417210884fbc12d02fb4316c4fb418e4647437581bb606ea06fd820b9090824be1d361006207f040146fd8387820888498421104f88200a37681bf6082e4483892f837c01c040e7408ce423322fad0bec84c204b5895686eb06ea86db8c8e830b04f882a20315c4f742aa814fe2b7a08028dda06fd824bd09308907023a082e870da387d1bac0dde06ff81bf812ac8482125f0a26142d0c7702ab0a068278082e8200a2fbd137c09bf060da1cf11cf48e7b46eb0376c0de00dee03808377c08cc8956445d082e831d0a06855d82b380a3028fe144e27fe200219c6103484a14697a1a60354c1a481a4e19fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19692 23787 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19692 23787 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 121, 123, 126, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b63 b72 b77 b84 b96 b103 b106
