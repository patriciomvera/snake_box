import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 96217938911367)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48932092846103))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174537)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 48933703852041)) (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 43435743043599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 48934106488855))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106505241)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345474257)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 70926084186217))) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522487) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362435670) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee50fea4c3263e321e591e808bd265a0217329ba4c32744e93084915288ae0256931f990afe4cd263fb61d6691a4c5c2c3c553d4986008336c18f625498aa0876443f9129498fea85c5410e5214996b885d327c93175d04394b9262be21fc89b24c23441a2a1fc90b7287f52649321710f71489262bb60cbb06184b1262b4a2ae09a24c76ec15b60b869c24c30cc64e235090eae821ca7f130801045e834ac14360c7d0b9188ec413f12389845e8348c11c52d89864c874e26b130a8b0415496266ea215fc9cc4c55743f91298994c887b8a631309b91ba88288c2bf92e8985ed8319a6d130b5d14a849a2614120c330f28820c43e7608bb056d87b6c18f6177b04138345c2c4e1d8d1400857343d9a08510eae8fc443f920873051e8a8826a130c01068b85c5c15b615db0f9d8276c186236098bc8855024c131f3d1590821ca54131fc30afe4c8262e7a22098bee87f2278130c33058a85c5448131fc904398a02612f61fdb044b4802615b60d169ff8c316c76612ff184cc8dfc62cf208e318a0824aa57e30c490ea5834ac19920a151de84d7c673e21ee292f8c59cc2e6539f194588266a53e30d2b0b7c4c7c62ee6087290f8c7d942aa93ef1866487ee43aa209f89378c78a42aa93af18b5a879745ee132f184008b4843d013cf18f428789259e31edb061d4d3c619b609db056d8576c2f4e17171fa04fdc64662173297b8c79b44f6208a717208bb0256e309d70656830da46e31f0d18c887b8a5ae3088b0fb54d5c62ce21fc892b8c5e5414f13971858a82da252e33ad11ce88752a42e3170b0f4d4f9c62e161d4b1d684d9c675a21d889338c5e6414413a718f2e8587464e30c0110088576c13b615410bc8830c43e760abb056d82f6c1a2e0c6717f049ec640221e6d15d8c576c154d33b18b858792a47631f210b7c4f6c62c2a08e30f4d8766c2e16168b0ea585eac75a215549758c7d94199136b18fe487f5470220c7a9558c76343d9932b185b883322456315db04ed4f2c618920b4b0ee583324156209989458c222c125608789058c3124142a16950664824a42ce53b318ed185cca56631e810eb8833224663170b062d4f4c6189208bd069185c8c2c6e0bf70b5e87ebc11c61e9b04cd8566c2e16088b054582c2c3a960d2b04358252c3cd622d11d68856243b1229d1066485ea477a30ba904fc4af463d02177111e8c32c419913dd184c58256a5ba3088b052d4d74610a21fc892e8c316c73a3170b1b684a74610020cb10f4082ad419420b0c9b68c7a6c4da30d2d0b714eb46189208e90fb48332245a308010b30855843d0134d1865e8220c150617729468c5504174217f89068c2c2c3d013f51852c8316417c93751865e826e4128608b895a8c286c18f933518edc87fe246a30c7d0b858286a5aa3170b0b554d5461866156311904e5462f46177294a8c2aec7e220bdb0eae8b94618ce1f3c9b28c26843f1126518aed859ec3f912a518aed85eea64a30cbd0b218290c2fe52c518f50820c268a30c33063d825ec15b61fdb0aa385e9c112e1fd50f9e85cf43aba2a1099c8c75a464221fd50eae87d1c3e7a1fdb05334a6462e1a31918acd82a2c3cd53e91863e87a8c3dc53691972087f224d230c330b3d82d1c10ce1717100887f242e7a1d690fee87f5461230b7304394824672221fd49f88c30cc3e760abb056d82f6c18f60d17063387f2410e61fdd0b9e494462bb60cba9c88c225410e529118600832f43c6a153505af82d743e7a20a104e64a84617e608729908c30cc3fba1d69043987f541a2e3811856d8551a502315db04334c0463fba08729008c219c2e2e2fe1940087cf26fc30cbd04b38585c2bfa33e18be98590c10653de18600832f4147e166f0b0f879fc2a8215fd068a8576414120ad306924eb861a1637609570c3004197a09190b2b876dc2d9e0a2f0b87832143fc22b81045c8576c3ff537618600832f43e7a17a70fd38219c15b61edb0aed8599c194e1617041985f4c2c8615fd0f1a874d410d93a61862485a44129a0cc90be687f342cea0a1d0fb48fe843d2a1f0905344fe86189215550bd482a224f4308e50b394ee8610020aa1065087b1247431f5314d085f4a5b430a1305498780c2d320bb694d0c3004197a0c170f0b82b6c17b60cdb0b338201c2bfa37410fec87ae469430ce10af085502714317350ea64a286468238210f7148286484216269f90c786c1516165a9b90c2e54194a0d130b394ac861a2e3321856d85e9a46431e7304314f4863db60ca69690c22f41616212114104e486117a1d4b13e0884862e160d2319404b886197a09030f81820ca744316150b7c4a886192a0b689910c338c44430ba3055a4f0863f1a158c9610c56341859342184ac854e248431edb0fd34e086181617329410c2c2c191620218b8582a2c3d36165b16e049f063a961f4b0b858262c3d36095b16e0c8d042e6625c1860585b8a73830c490ecf8332263830c490f4f833227d833741065c4bb063dd21de90fe449b0618f6167b056d8576c182e09671660cdd04106534c18edd85eec15b615db068b8219c7e8328010b9e4bd06112615fc9ba0c32f4184617c30afe4ad0618921f490b9948d06101616e29ea0c7e24109217f112a0c7ec42a8139418f4d85c2c13d5314184458266a42830ba306714f9062aa21e809720c2b6c18f53641863e87a041a36098b0f454c90618020cbd041c8250c2a821fc104dc4e10615521f3c9420c7f0c3d7130418f518338a40830adb0aed8336c2f7627818aa085fc43f112b818b8b8a0047301238186008276c2f76154105f887e2273030cbb0b3d8219c43030c31041885cf43e7a15690f5487f2255030adb066d4ca063d360ce29140c5d942e4a15549640c300413b617bb0fc48212417e220818bd8855027e030bfb040382b6c17b60c7b0fdd87f242be21f889e80c58542bf12d018ed1823942cf125018bec8550272030c01065e85e643f3215fd0b338259c3ace0adb0aed87f6c3e76167b0bed820c448031fc90ba88550250030c330b058242c10e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32658619822543de609f30ffc85cf466421f069432c30cc1a2a1d5319c24fe9619e21dc497d2c31ec17ca0adb04234ee963e3a095e95d2c8d14156d33a584008312412220d1104fc4d69617f630e892d2c3004197a1e35049a8e4a2434b17a7063382b6c17b60c7b055d8d5e2554b16b50f2e87b32454b17a70f9e4f2961866175d05b9888143f9138a58ef289112514b0cbb1a7c8829610a20c309f92c34ac18b617330b0a827e2764b0c491d68855543fca0a150b428332415620a449c92c2e642bf9292585c587a6c4da21f609f12c200418921631049882912744b0c9d13a48ae04176215db0bdd87e242be22fc50fe48a0245001202585548b1e418612fc585d88a914495208309de2c79442bf12bc58600826e43d720bc112804b716197a15631e6249716117a0cbd0ab18286c11360c7d04c1855d418861e59045c87ae42e063cc58afe8788c2cce0adb0bb34e316117a0a1b0b4c831f2418b0c49063285a125e8b2885045d8a5443db60b5d04288a7e2468b08010624858c43c621e8892a2c200418921631049882112428b0d050b714f91618660d170f4b890124c8b35d90bee8d3c2548b0abb1f8882f6c12ba2e509622c7b043b1134458eb285552488b175d0bb94e11618921d4b0b558dd6419913f858aa38aa046f0b34a1060049e1618660b470b8b8ce16700a1fd491c2c5a1c3f0e1e850b124d61615620cc892c2c21cc192a1fd494c2c5554630b17ab0b458766c2dc52e8598fc8752a6d0b1fc91342c76a45d613a85860285fe43a8616629142c5eac2aa93c858ed483322590b34510fe487c54672229389442cd414180130858ed585552410b17ab0b458766a5e0b2d0505d1823943dc61e9b0b8588c161a560c5b113c4b416174635f09a82c20c418621f511b044a4162e66310598fc8316a420b3279062d4f816197a1ffb04b38c6224c0b0c0104188af64640b1f510aa0488163e2a08d10fea8b8e4106124058bf9821ca700b15e504394a01618020be10b70855027ff3170b0ed187a6c3dc527f98b8b8efe67c92201095fcc336c13b60adb0aed8551c402225f984d487f5273f320f904154a7e63af615a898fcc5c2c3d3616e29f7cc24ac62821ee29b7cc30cc13521de510e4874f265f32541042448be611a20b689e7cc56c42a812cf985d88212269f30cbb0b3d8b4a271f31fd50f72821ca61f31e6b107cc2a2c2b3616e297bcc345c2e2e0897056d8576c3fb61f3b04ed825ec6af30c010418830c43ea208d112a4485e63f120849173cc300410620c3104d0877042a8132798b85822aa44f33a210b994f1e618a20c30963cc2aec5d121f3c923cc7e2470f3084904f88950260f30c010fc48212413e220809bdcc75a44f730c330f34832543f121dbb0bdd82b6c2bb60d1704338a6e610e6095d0e9e486e67e420c7c9f5cc22f416161e8b0b858262c14d61e9b068d878343dc60803063e492e62c4215409c5cc27c419a20b68985cc55c42cd21dc50f2c828126e730cbd0af887894144a17430b6948ce64d2215db0bdd87e2412d21e69149cc5cf43faa2139853387f6c3e8d2e398ba382f6c157526398f3487f5274730cbd04c68b0e4120615fc9e1cc25a42e792c39865e832343c86098c9c1cc336c13b60adb0aed876ec2f4e167b0424886643e792bd985c8830c267b308491528880427bb31edb0bfd4b766178208b89aecc30cc13b634f10aed82f742cf6171710088f9243f9126d984008758447312ad99ba08cb2265b30c5d0ba648b6617460a789e6cc571c178e17c7056d8576c17b61667068b8219c3c2e2b189bacc2dc4102a1ec49dacc7a043ee20a8899acc2a2c2cb632a89eacc773c2c460c01065e824641a321dcf0b5c826745cb30bfb0ffd8201c15b615db05ed8345c10ce20110f0b8fa6248b308bd05c185b6250b309a315a84c16665620a88902cc32f42fb62e990fed8208c17861d670afe4ce6611161eaa91ccc79843d013d99840082c2c593209210f404e66611ca155494ccc2c2c2e160b8a90ccc2aa43f913e99996485cf25d330cdb04ed8d3c415b615db060b85c5c65922010964cc5cac2d560a850f624e26616160c8b0b8582a2c3d36165b19548238a4e331f050fd74ec6662320800958cc32f4133a1f3d0b9e8cb246a330bc30411857f272330c930afe4a4663e2623a8988cc2c2c7f121e809f0cc54e45c330801045e8556468420c7d16c487a02443309990b3c4f066117a16c31a344d06618920a1b0f0d85c2c15161e4b0ba5897a25fd30a1b0f0d85c2c15161e9b0b2d88d04766228a096f4c22f41a460ae292f4c332475a217710ac44c7a62cea1f6c90f4c22f43d860ac3063e4dba61892392106718332475a21e9b050a87b743aa2177110944e3a615960a689474c7c4c2ee530e98600832f412320d19045c4dda646621fca93b4c85c43a953b698638876442b513369865e830cc3aa617531ab4c21cc2bfa17170aed8259a62d30c3d0e9e485a618660cdb04ed82b6c2bb60c970b8b8c7c264d30b8712d487d4c2c492c6990048571a68d309c3063e491a62bb617169c34c30cc40221f3d0aed85e9c6fc20adb0f898345c10e52ba98ece826742b1d23a98ea9821ca7b530d2b062d8f4042e6525a98f5d82e1c3c120a2498d4c30cc3f9215690fee82f4410e61d5d0b284aaa63e6a1e809954c202c704122a98b8582d6a79531f3b05fd89ca2695320090439492a63f920a7b0f6d82cec15a120a98aec85fe27e53099d17144bca612ea1e809b94c598c3ff127298418830c43d7209b90f2882a4461912d298fe482344106125298f1187ae27253155f0f8e8b8a26253085104e6484a614d2170b05654b8a657020c8d1314c576c178d3a298bee8e622545315470ba387d1c15b60bdb0fed831ec15760a6710c04c0a6159208d1041882aec7e220bdb1c644ef2618660c7b04bd82b6c3fb615470bd38225c3faa173d0f728872617ba08729f64c2e8c3dc52ec9861987b94168a08730ea985f4a65930c33041987f4c12e634c984f9821ca49931f2906644e3262e8e) (ReplayFast.packedGroup 6 0x1e750f0688bf411e63c21041648bf6197a0c430fb68796415ee1f530ff887e243b76087b056d87f6c150e0b870b338245c124a15fd0be98324c3d09257d8ad18bd742dc6099b0445821ac156a1e750f06499f62ce63a7d8fb985cca54fb1ee311b88566c2ec20a8b0bc54d1f612ba1772923ec58b4105a0b5104268bfc416c20ce90aaa82be414f13bbd8f2f822dc477933bd9c66822f2477b0a3f195e4f6f62b46173296dec2004117a2f5d141085b8c3e1a170d0f4d825d42e161e81050d822d418f932bd8eff8acf2457b08010f0682304751934bd840a83322497b08010f3a8bd742dc61e0d0f4d823042e163a8d0ab58f082567b08bd11ae8b3743d5e0bff0fff890f46c7a32a90f718a6243d361e7511a84d8f6117a0c5b0b2d85c2c15160a6b0f0d85c34687b1e75063e490f610022ddd19548316c2cb6170b0545829ac19161f0d0b8685cd4116a26dd05df4b77610021ee314c488dc43d361735045a85c2c177e0b0b136ec22b43d0216210eba8e9c43cfd3cdd845a8bca259bb20dd045e8268c18fa0a1b10108786a41bb2f5d0f3a85c325ebb0a6b0f3589d762e160a8b062d8566c5b81235d8400822f47e9a1eaf05ff87ffc7b3a32a9062d8296c2cb6170b044582a2c14d61e9b05758322c3c3622d10f2783274725a08ad05df8c10418fa1e750671878343f1a08c11a4648e7616821e809ecec2004189208bd16768afb43dc61e9b04cd8566c3b36170b044582a2c2d160b0b0b95833ac1436089b062d832ac3ed61feb058d85e6c3cd617ab116885ccc3c9e0c9d1c96822b4177e381d063e85cd43c1a0b210f4082d042e821f410ba68780c2cba30cd0489828a4108a1555060a85a12703b08010f3a8783411821e810f10834842c5a08f306214afb6100222ed0b7187a6c2b36170b054582c2c3cd622d10f2783274725a08ad05df879d43c1a08c1134648bb663f22859045e4b3b614662c6d0ed182004117a1ee30f4d8266c2b36170b044582a2c16160a1b0fb582c6c3cd622d1063e8793c193a392d045682efc2e6a1e0d059087a0416821f410ba6829cc3c052c6d840083124117a0abd0b7187a6c1336159b0b858222c15160b0b0ea5830ac1a5616ab067585bac13d6089b0fcd8332c3b96092b0ead879ac45a226d90b568793c193a1da31c96822b4177e1e750f06823043d0209210f10834842c5a0c43131685a5419ca176506648b2643dba16529c96ce6044e9215db05d88276c2f762a451f1a498b63cea3a2d8400831243c1a08c10f40824843c420d2106218a7342ca6176d1d4687b74109a178d06648b40414f2167304cc856e43f0a15f90aca87ca2539b32cd0afc8f6643d8a15b916aa829e4170a164d0b394cb36189208150ff2833242b7224cd84c8829e2719b0c7d18fc8286a619b0c490b94859727e9b0c55052a82e54689a334c9da6ce60454a21f8899a6c2004117a2c4d05a0823043e8216e30f4d8566c2e160a8b050d879ac3c1a1e75063e8c936134637f09126c587c2e4a09ee9626cc3e44899344d95c688b42489b08010f5782ffc3ffe1e4f064e8ce343c1a0b210f408ae3663f20b0a99c6c20043bea37f51c4689a34156a0bbf0fd5822b43cba32710b858588441a1268d8fc68ea36100216e30f4d85c2c16160ceb1a46c7a043c420c2c9c46c2004117a1ee30f4d8266c2e16088b05858752c19d60a1b044d87e6c18b60ccb043585e6c3ab61e81063e82ad43c420d21062183124185a162d042685e3411e617330b398344c2e4a17850b2987ca43dba0cc89bfac2004117a0abd0b9a8fae4177e1e810456879742c4232709cfac3004197a08490edd82eec2f760adb0f6d8576c19b61667061d8311c168e15410afe87f547ea20a20987ac5ccc41eb08bd062d8596c2e160a8b0f4d8786c7d213375865e8558c3fba156913c2876e475093975865e830cc2fc6081305364f9d6197a15fd0b2c8dd424ceb0c01065e829b418da0a831c3a856a42f8208cd063a4e1d6186615730b728564a40eb0b59063e4fed612ba087297dac32f45b6a0c3293dac305c4b6a369095dac7f642bf933b586008276c2f76247896dac5f8c3fc617d292dac585c122e15db0fed8219c10f6173d04b487e224d6b374104dc4ead63da617d2955ac98e43f1132b59c2082122456b1da50ad28793a596b15db0b0b4d2d6197a0cfd057e82ffc189e0d0b0ece8e6042bb609db0bdd87e2410922e791d1a87cec15760adb05ed831ec18ce3c390fe44f8d65cf21f88971ac767455c13635848e87d4c2fd93a35845488092546b0c330f9d82aec15b60bdb063d8345c2e8e25850fe44c0d62b421540901ac5b742e653fd5856d87cec5cf137d593a487e2419522e7919eac30cc15763f1105ed82dcc5ca125d5866d831ec480129d58600832f43e760cbb056d8576c19b616670ffd87ae413720b990ecc857f4107215409c6ac200445a23ad1048687cd42d5a1e81047887db42b121f25052948d5610e237489eaac85c418b52d558400831242cf208790f08856e262ab0a930b36485563db616da9f2acae04545221650aed8276c3ff6172705538259c7b292c558f9e8ab642e79245586198558c3aaa0b730f9e85e9c15b61f070b738dca2772b0c33043982254432a1fd49ecac30cc41ca36150439822543faa389510cacf2543f4e0c670f6d82f6c188e0abb05f285aa418613c958f9e85cf413521fdd18724e256605216e50fe48fc4418f63bc9061882b6c135a1e3b0bd387cf418020cbd0f2e859443b021dc10be082f042cda099312c44d85618020c3315f28c3a4434a1f3d05b98f2942eba1fd5063d82b6c3c761f3b0418830c417f22dd90b284ef963dca1f4495f2c75743e7a17a7063382b6c17b60c7b055d820c4186208d11ae84fb9618020cbd0ab1823542c162801058b8bde43db60d19058c87df4110e1ee71b944c3965f4a1fc89072ccd9461d221a5130287cf43e762e411e524cd9618660873044a87f5413ca3f1118748981252cb15db0ffd8c3a242cb0d17044b82b6c3fb61f3b0bd3825ec4301))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x238096f5c327452d535eb8b7f8342c3ffd39eb845e832f41866356b0f7e876cc2dfe236b1c6688bac65d72fb50fff48bae18020c17048b82b6c3fb60cdb063d821ec10921f891039859fc10a62a2b050f4adae2b320ae50fa248dae2b3a1d9d1dde87cfa6ad7266b1f358c5ac52d71e9d0f7f4c5ae2b3a1d9d1d154f9ae12fe1d9d0fbf4d9ae4fe617329335c30cc40d60b9d0bce828bc12fe1d3d04338576c3efe33bd04c18d04a40d70c01065e8a4ac1a321719115587d3c4b5623ab8fc487eec17b608071874496ae677a08530417877c461d20bfb040382b6c17b60c7b0fdd8b3e43f9122ab8619894ac3fe2082f19de82e4c2e660c731595858942e2a372b84398345c15b635a49595c2e1c3f0e0adb0aed876ec631608489295c7e24689209249495c87cc3dfe08bd11158e3325c5715db05a385c5c52913a2b9dde822fa545715f105f88beca44570c01065e830cc13063bbd102585e4c10a61733045f879fc18e628cb0ef885fc47c9633330424821cc3b760bbb0bdd82f7415b61edb0aed8336c18f61667061d8219c2a821fc90afe874f410b20bb50f548288251970c01065e830cc3f121dbb0fdd82b6c17b60cdb0b538599c1a2e08070afe821cc1446350b04dc8852e10b215409f25c300418661df10bf889a2c6666154104398336c13b60bdd056d8576c2f4e167b15854812e777a08bf0b0f8ea2c10921f890ff8857c43cfe0b930b99831cc631615db134588e0263170c330b3d82d1c2e2e330b043949a2e6e160c009d45c3004197a1dbb0fdd82b6c17b60cdb0b338201c2bfa0a2304dc87ae45e17085912804dc2e3f8215b113288f812561721990e9e4cc2e2be217150fe4832a43fa9350b85ee833d43fd9390b8aed8276c5cf1310b860082e8413e21fc90554832a4581615db0ffd8259c781737410f5c4b02e18660b47043385c5c3faa2a110e9e4802e3e7629d517f9c2b6c2cce374093f9c31f47ff20a1a95f9c212440e61f8891f9c5f0c3fa53df3860087f241a1215b104dd885542a8131f39ba087f4a43e733bd04c18d04c2bb60cbb0b3d8f9cc7ee608490fc48300465f224f386008e3ce134209f10fe4822a43ba13f73865e876ec10f60adb0fed8599c122e281291b9c30cc3be217dd0fc4874f410f609730fed8245c2fa53e73865e8336c2fb60adb0fed8305c3ace28129139c57c474653c73845e8fccc10a61733063e8568c64920a1a9039c30042fe2363297d9ce8cc2a8137b38554832a43a7a1fd519d9c2fcc187923b3843d8a6cc3fb60bc3048b87f4a73671fb104244a6ce197a1dbb043d82b6c3fb61667048b857f410461fd29959c594c63f21f9a9e59c32f419b617db056d87f6c182e1d671a8c87f4a7e67179319de4bcce195a2b809b99c7cb478f127338b0b8d04c17861fd29999c30041a2e1717044b82b6c2bb61fdb0edd8276c12f608490fc48d8ce2a821df11d19c56c43f912a3386008305c3c2e0917056d82f6c3fb60cdb0b338201c10f61541135a87f04109127d3866d8276c15b615db0edd859ec5ba708490fc482ec473a71df10fe44a74e10020c490b18878c4126215310ba4826dc3dee15f70bfb8283c2c020d010b248552473c617770f8e8dd4c5ea71da504874dd4e76a6275386858243a76a708bd0b7187a6c2b36170b054585aac19d609eb040d8286c3f360c5b04a5831f41306299316c982adc4ffa34531ac982bda68a737930ae287edc121e1f531a098fe4e195a15db1cc04de4e197a1f2506528243c3f6e0bb70fa98bc4a5b270cad1c964d64e2eea1f6c92c9c5fc42a8139938b1187a32532708bd0ec985e0c3f06289306568d84c522617330eee831cc2c5a1e51041889d24746a3f109449c2adc4ffa324306568944a5e2716230fe98305c3c2e0adb05ed8599c100e15fd0fcc89ad24a2736130b298a44e2eda090f056e8d04c5c2728110b9e4d84e18661f7304878d04c2bb6171710088f9244d213413865e8259c2c2e28138afe87f4c1a0617d29ff1c57f45fc70adb0b334df8e3cba16b50f9e85e9c3f4e0adb0f6d8209c2c4e2ab092f1c5e842a8139e3845e8243c1a163ce31c664fb8e197a1ffb04b38585c744637410afe85d4c3fa53ce384c1876945e061ee30f4d8266c2b361d9b0b858222c1516168b042585aac2ad60ceb04f58206c11361f9b062d87e2c3b96092b065585e6c3ab6178b04a5820ac3cd609cb0bd58ac8c16121d9d0f3a8d68c53113063860b8585c122e0adb0aed87f6c18f60867043d874f43f12155d17244d68e2ec232a31f518310c45fa0b590fdb4fa8e117a1d930fc18e28c1272089905db4ca8e3c7208a5062182edc69471d931c514928e2b8a1fb69c51c2a4c10e217d304248245c3fb6087a9b91c7e242d4e3b23856d876ea56470cbd055b89ff47b8608f70ac685644115a3c231cc08576c3ff609670b0b857f474470cbd135a8dd042d0608329e11c247415ee15751f7e85ccc185a1e51041887cec19760adb0aed8b4042cce1ffb0f8c89ad27b87089d12a1879d43c1a1f6d062182bdc5e8617330f098aff43f6e1f531a6182edc194a0a450bca8ae9269870a930be988e843c2e30c3861187e6417b63d8297a1c28cc3bba162d041682d4419f2084d0bc68dc844ae22ba492a1c22f43b2617830fc18a6243c1a0b61194185ccc648622430fdb4c90e3e4a1ec49121c5b142ca6176d056e8e60c574a179516c18284c1a2617d312a28785c53421f1905ed8308c7b07080704dc4b60e2ce60a450b268bfc273070b95065282edc1a260a930b3985f4c18ba3a838b0b8aa0e50221d3c9941c28cc11e61e1304168213461060b9506528886261072ba50bca8291448f92f038b51895f45eba16e30f4d8266c2e16088b0b55855ac19d609eb044d8316c10d617330fb98fbf415ee091d1efe82adc57fa34030fdb4b00e3f1a082c9a01c79d43c1a0b3505d1823dc2b1a08ad1c2489a24185927fd8f4a8565457492bfd8f92830542f2615c49efec22f46dfa1fb7060a85e4c178a08431110878327dfb157505c987db26dfb) (ReplayFast.packedGroup 6 0x15db05ed874ec3af60ca7054b832ec168e08071ebb87f5246ef0bb1133a4f5de17620c0110bb82254426e098118bbc76447a2d21778600832f418660873143b833742b5230b705e08962278ef0d17199982b6c2fe238778edd87e2250ef0c331b9b87e243b760bbb0fdd82b6c3db60bdb068b875ec15f60cc7065382a5c100e08731f5b87bfa436f0cad17034fade5c0e0cad0bae8cadc176215a8955bc76843ba132b7845487e44616e3e750f49879b42ee616cd063a4c2de69a216930f364fcde3cea082c979bc56d42bf93737860085fc4766f27d30aa04acde17b22840999bc2004117a0a350b1a820b26a6f0c5b05ad85ccc2de63f330b0f484de186615f31d1b4b8de18021547102082d1a746f0c0106198c75c3f121dbb0bdd82b6c2bb60cdb0b53832ec168e0d270433855043faa0bf30ff68768419ea35d70aae874f26baf15630ee8820c410a20aac98ebc30042fe21541066d85b6c15b61edb0f9d876ec2a8e0b3b042487f54115208951e8b4a35e492e3d9710ab4835e18020c17048b82b6c3fb60cdb043d89e0266af166704b38759c15b615db0fed876ec2cf617db15f94855e6f2e32171d2b8815c4a2e31169d2bc32f450ae24570afe8599c15b61dbb167c4915e162621e70be94a15e70ce3f73167c4815e122e1fdb043d8b3e26f2f333b0fea82ec410921dbb17f18e69a7b2f0aa914a34b65e3b8a3399052d4965e18b60b5b0b7985cca632f3fe30edd4865e18ea1e6c9f4bc30042a822a3311b349a5e18921d4b04f5833243dba08ec9e4bc20542b892c97866d8dcec2db524978ad88212410f61fdb048b856c410921dbb0fdd82b6c17b6166704038891a7a2f0ad10ee84b45e16262e210bb94945e2e2632169c8bc5c4c7f7529178b6e88eea622f33e1065e4845e66420cda9f0bc336c2fb60adb0fed82fec182e3966990bc30cc10e60bb1068b8ec8c109124178619876c410921dbb05dd82b6c3db60a87068b8561c130a33e7843987c4c11893de784ee85bca5bcf17130be94d79e18021ddb04038550410721eb890f3ce19c5c42177310b48325c152e1697056d87b6c2bb60c7b05f382eec4d36346704244c39e2bb620e78ffd8259c58cd2f678fea8dd9e2a8e0b471db3c2b6c2bb616671e3348d9e19b617db056d87f6c17f639678eb38891a52cf36510ee84c59e78ce15db065d8899c3f1226678fdd821ec17b61fdb15234899e434e0c009e33c7fec58cf161711234d19e3f1220730f694e19e18020c17048b82b6c3fb60cdb05f3821ec2a821f890bf882fc43da53da78fe98785c17b608070f5c4e69e10f620470fed8245a434f09a10ee84fa9e18020c3304398345c162e1717056d87b6c2bb61dbb0bf38276c470228271a094c29e3c5a2dc71b93834b42a7d3727865e830cc4a4e0bc31013857cc16860873163487a324a4f0c01065e830cc2bfa08231013857cc10e60d17058b85c5c15b61edb0aed876ec2fce09db11c08a09e3f1225930f694809e180223b30fe98f2cc3f121e170aa085e8417b617c70f464b71e18020cbd0696854fc458e0c97054b82b6c3db60cdb050b85504508e2d470afe48b1e18020cbd13a3857f417862d470aa08336c79660adb05a18571c3d19274784118a11c69a21e1704c682f6c2f8d2d47857a82f0c3d1a224905e34a51e109231478edd87eec10f60adb05ed87f6c2cce2a4784038245c448f0cbd1ba08e88c3fa61eb90ba1857f2508f0b130411820ca408f0c330af98c7ca5f0f0ba30f7188e1c16993b878f8c8b412570f1ee30ea688e1e5ae2099a9ec3c2cb4414a16be9ac3c32ec2e0e0b470ee882de43bf21fd49f43c780c128a1f1b0b4582aaa750f0c490b7187a6c2e161d4b062d82d6c1992207b0b994a21e2dc623bb1fb887a6a7e0f0ca904f2821243b721dbb056d8281a660f0a23150448c1e186608670b8b8c0443a7925078edd85e9c182e08490e9e85eb42fa52e078619876ec2f7634c1056d8576c17e60d171dfc4b01e168e1f470aed87f6c2f760a67195a4801e195209a919ec4bfee17ba1d3c9bfdc30cc5bf62c7b1abd85f4c12e62965193d4b7ee3aaa23ab0619859a412d236fb0ab982dcc750617d29b7dc558c5ef615db0bdd8585c109217d30bd6874f42f4e0adb0f8385b9c41f73e450bfc8798a5ef70c330ab18321c13ce17170acb85fe410e62d7b8f3185fca6af7367b0aed85eec3f121e6904b487f5442721d3c9b3dc2d1c10ce1fd50eb4874f264f70c3305a385c5c4b092c7b8b0b8245c2bb61fdb05a3821ec5569207b8f0a8eeea7f770c3304398345c6e760b169dddc57742de52bbb860082e841a1123bb8b7185bcc45521e9a9addc32f418661d930ad28c4145d3608fd057e85ecc3c6e1eb3067f8a08479b6081f1f9982ffc2e661d9d06858e8ea617708ad0f9e482ee2fba0bed179dc56b43a79373b856d87b6c2f4e1da718b44ccee1802154705a382b6c2bb60cdb063d85eec627708490fc487ec42a8209f1131dc2ec43f913a3b845e89fcc117a1783042985b8c5eba1e9b04cd85c2c11161d4b0615834ac2d5616eb04f58226c3f360ccb0ee5824ac3ab61ead18ed8e28c15dd31db8bb285c94696a0cad045682cfc137e170d0ad189b6474593cdb845e8327417fe0d0b19de87e0c2dc61e9b0b858752c1a56325b0aed859ec168e2e5b0fea85f94162a0d150fe4821bc105215f90ea88e7025cb71d551bcd8a16c3fe215f11e2d4c96e2f7639b311c04f16e2cf60ba7043387f2413523168942dc7e243b760adb054382e1c79e1379b964085b942bb6167b0fe4857c43f121dbb043d82b6c3fb60b87048b878942a8a17d2974dce7ac6bd62a9a934dc21247bd61f88954dcf26c12fe229b868587dfa7937249b0f178342c3d5d249b845e8b7ac4c360d0b14008345c2e2e0897056d8576c3fb61dbb04ed825ec10921f8910398f7ac3cfe161f1f998214c6cd52e1b983c876c43f91261b8f7f830cc3c160a0b04398345c2e2e0897056d8576c3fb61dbb04ed825ec10921f89103987efc677a08530ff78f7ae44e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d0aae9c702cf83095519548316c67622ba4b5e0c5cf416ba2208b9e0c576ca78309670b0b9db02878315fd3ee0c30cc2cce0967056d8576c2f4e167b0b8b880442e7a69c185ae87574e38330110fe4547063b460a78b0e0c75643d0141c1860088164bd830ae10ef0855029d830cad1f2a5db06197a72c11399820cc3d1a098d05a182a0c2bf972c19a8c832f2a58308010530825843d017cc1865e830cc2ea61d533a60c57f416260872b260c31242e3e177704eb83322d183092f17f75230618020cbd0fec85f648183214b0afe5fd06197a17990fcc8867a9e830aa50f275dd0618661fc9063d829ec15b61edb0bd38769c2e7a09ed04f9830f2868324df2aa0878b46dbe2690a6a0c79a443be1fc8aaa0c243c2cbe17ff0eff85abc116e0c3f045f8e2fc3cfe46410f2a8caa418b6170b0f4d8d77c42820bbea320c30047cfe5f810fe4831ec14f6167b056d87b6c2bb61f3b0edd82fec2a8e09bb04ed821243f121fd50fd888e042a822bbb04d087744747e2a5eafc0c76a4676a15db0a9d832ec11f61e0706438291c168e086704f38565c4d221fd50ab283414b3016d81862487a6c1336170b04458752c199624c8acc0c2004189208bd1aef82efc2cea68010b378e4844da20cc90f4d8266c2e16088b050d8226c18b6092b0fb58756c9c020ba304c8859e43e3267010b0f87f9481020c5d0ba6827042c0632f11d8c8f1cc3eb20c42a040ccf7c460e1d3d04f7831cc15ba16991a9b59c06186615f10fc4876ec17760adb0f6d8336c150e0b8705f3830ec8a0233df118387a143e663738a280c300418ba095d0b1e85d3417ca0b69059a821c42ea21ed10510855029c0308bd0ab189e142bca0ae50fb987f74460e09ef1482831742b4616730b09831f413061e630bf98764c188608d90b0f8fc044b8968018600822f4197a33750468874f471720b690ee8825742be2161f127f82e442af215410bfc830142fb61e590ea187f6c2dc61d670f4d857f42e161dfd050d8226c18b63c730621831f249ff0c01065e876e454be165105f285fe4180a084905e08750c3b760bbb056d87b6c150e16670ac3826142bfa099306624f9fe6f720c010fe4831ec14f6167b04bd82b6c3db615db0fed87cec3b7617a70f238769c13b60897042487e243f6223810aa085884134234bf1aef87744177e365f1ccf82a44152a1d3d0fb98cbc44da20c5d148287cd4797f099b0ad188522697f09051b2f859ba717f0c0106198cd5c78ee27d31bef876ec2f760adb0aed831ec2ef616a70f4b8219c4d221fc90ef885f744f721d3d05b482574547e08729d1fc75e411712a3f9a1f85d443da215410fd88c0fa687f0cbd046985fcc2a861fec981fc32f42bfa08751cfa4bf7e3cea162c9befcf504180127df86828bd7277bf399f0fea4af7e2af21fd499efc8c1c3dca357a9eefc24841a421dc49aefc22b44d223b4d13a48a544721521df9fea831ea7dbf0cad17998db7e4e923b4d0aed8276c2f762e791bea87cec46723690926fc32b44d2215db04ed85eec178e08491daf87e224ebf0ad906214ed7e18021fb119da855043f9217a1063d8323415b60bad11524c57e2be20d151b584f97e2b461672972fc226c1885365f861982254733e29b8952fc30cc10e2285f19da8ae7c2bb60b73052382f9250bf1fc9063d829ec15b61edb042385e9c3b4e239e95cfc25a4550633b491cfc30cc10e20be50f998257462d1399f99d9830ca533f177905f24c67e63f20cea90cfcd79c2bf93e9f8564892bc10160c0b0f2a885bc76de241f04878597c2ffe1dff0b57822dc187e1733062d85c2c3bd6391f045f8b3e42f7615db05a3832b4400e2e070fea4e47e13ea2b3d130f8801c580e1fd517038b3e24c3f3c1f04b682872543f0cbd04818320c13713c1f85d885574551e0848920fcfbbc403d381f8516830b42cea1ddc900fc2ec44cce084897f7c2004117a0c190f0c8233c3a9e24ef06224f7be10920bbb0bdd87b6c2bb61d7b04338dbe42b513eef86198599c3cce3357056d87b6c3b7615470bd38769c6f6608489277c84142e6538ef85fb82edc7c4a210515a04fdbe186609a90ef28d3243a793b6f8f7f8a51c2b6208a906008fa5c62ce1667056d87cec3b76296690b7c78b4695e1eff1ed78a9bc2a7d3a6f8f89821ca54df29470600856c415520ca904548dd9c3faa30a70b338759c15b61fdb0edd8571c2fb61f890aa085e8473253daf85968e13c2d7e1f3b065d82aec10a20adb0aed82f6c2cce17bb0ba3821242b620aa906548c29c3fa934af90038fc3a495f0c3314c787554195209a90ef285aa47e0e08490edd82eec2f761fbb043d82b6c3db615db05ed87f6c19b61d3b0f8382c9c2d4e15a70b338345c3d2e0c3b0ebd8331c194e1de7065d8349c10ce08070be38245c10e632cf19e7832b4400d33cf9ae787bfa479f16bf1ee7c7cb418612dcf907c82faa6b9f0c01065e88ecc12a615fd0411820cc15061683051085a34556e15409967c32f4689e36f9047f830dc15be153f06828e13c3dfe15530fe98fdcc148609430ffc85ebc18021563047c89b446bae0ad10f4d8794418621da104d085c2c155a1fed0ab5833ac171a0add0ac6828b2689f09ad19c78a13a709f1e2d1ec34a13e3dfe0cbd041e829b4112615fd19288254c3fa52b8f8581820ca671f2007112388dda7b1f0c0104568774418ea098105684a63e51ae290f0f7f8823c1762155d04248cf64551f1dbb05dd82b6c3db60b270ebd8331c194e1de704d6899d2411f0cad15874fc3e3c5a2c070fea8b81c746a08489587cb01c3faa21b7167c4f43e750e1f9304298c3d24a1f087306398ea1a521f0c0119ab8f1dc65ee17f11ffb87f54641e3b369507c57cc10e5320f8ad8821243b7617bb056d8576c3a760cbb18bb822544bed3ff785a38b8dc2bb615b10bdd8212257ef0a510ad44cfde14721eb891fbc7b8c1336088b0ead89e824bef28770ad88212417761fbb0f6d82f6c3af60ca7054b8201c42ed32f78fc4876ec177617bb0fdd82b6c3db6) (ReplayFast.packedGroup 6 0xbb1061987f2412f61fdb044b99fc610e647f18b898257410d95bf186198558c2cf61e0704338279c2e2e16630439967c4a722156f0ec987b9446e624170fe4567c618925ef10edc990447e66207b0664820a4c1e15ef1b71885f743f92175d0fc882ec47bdd46f18ab187fec3ece2528b578c30ccf6e269710bd987ecc19fe4771062782ffc1a160c492bb893dc419920b650aaa830a4696a08ad116c826fac1e3167b064387f243e2a08d1060253dc6777664111f9955dc615de34a329c851dc6f0e20c48bdb8c312418661db305d985bfc2cfe78710b2787ffc1a162fb526b8c305c122e0adb0fed8336c18f6087b15f95a5c6db62617104cf8342c3cbd61718619991c41a161e0b04bf87efc10e63c77068b85c5c3e2e1f8f056d8576c17b63ad13e6882fec12ce15553bd889ad46e827f410477591c618924bb13c38ceb44f9a215553bd882a145d6260718aee8eeec16e21793053482544d02177b1862482d94199215dd1ddd98a442f267bd0a5d8c7bfc3cfe1f7f0f278f1dc50017db18bed8cd242bf96db1bd588797ca36269b10f7f596c6197a1ffb04b38e494117169b18fbf8793ce3633e9f3fc8546c618923ad13e68855543eca0cc90aee8eeec16e262910bc99b0c2f5630c3329589d2c42cca1e6517b354ac618660b9d0bce825fc3a7a17a71db38219ae96374d134e8942c4f9a264d10f87979444db24ec10ac7542c610020c01045e998c4fc620b8f0f879ea447c2e1fc90ed485f743e2a6911046882da42ae208090aa0875043d02593132088fccc18fa0ad92c28514c640160b910ee8564c610020a8531c88b264774208f30f90858b2fc633ad13b1885552dc6366110f8a89e12ec630c493d488da12cc630c490414833242bba3bbb0ec985e4c7e661dfd32188eb4416e26c31bde8829a4593209510b6c590c618661f0f32088223cbfa2166704b382b6c2bb60c170b8b93a42bfa30cbd0afe8dd0417b23da6abe8c2f6c100d67d184ba91f463a821e80bde8c200475a20b710aaa829a412a21e81340887a642d621d85054485584118208f50f01820b43d46158cb4e8c31243f1e3ad10aaa9f344c5a208f30bc98fcccf52252d10fe4820a419920b710534825442db26411164c54b464d0a0c48b168c312440f62eb0be68c22f4a5826cd18a9c9794440e974d185848fa7c91a164d1845e8fccc18fa207b05ac9614291a36f513068877f4daa160d1845e8fccc18fa207b23285bd4618661fbf19ab8f1dc628e3741043987e242fe26351151982c4c10656351865e8cd5ced220b530afe5b546868276510ec99f944628e4d910fc48599c3cce0adb0f6d8941c3b4e0969061e5f94666ae4d90af28c20042a722d8930e05d946522e207b320898e428ca3080104c19614415b21e810ea08fa9ce8a231471f4b821243f1209f128285d146197a3357106b857f416262cc0ac28c20043b8a0c43065085bc2a0a31fc9136085eb4722d7f91864290d0450020d170b8b8225c15b615db0fed876ec12f64b91af8882122e7231f93148b54e4640f66391840082a14ec2209c5045085bc29b230c01065e8dd042bfa1fd30f0b8a8cc17b609811af35c64618660c7b04bd82b6c3fb60c17044b93a4674de17d2bb48ccd5c2fe23741151987f4af5230c7b0b3d9aa4615b615db26485ca462bba082ca948cb86c10916291845e8286c18fa179312cb5b24619b21e80a648c2fec182e549184b38891ac92308bd0f4d8566c2e160a8b05858286c105626d9063e82d642a715f1199da898eade23234110b88fc92ee230cf3057985b8c728208ecbd88c345462be1fd50fc48a944168d5311845e8577477761d510bc1858b2da230801045e828642c322304b288cc51ce8221f88bc88c5b74172623bab488c30cc2ef61f7b056d87b6c2a8e17a7058b87f5461221d3cbb08c30542b895611868a82892cc230c330b3d8219c2e2e1fc91f24874f2e4231dbb05dd82b6c3db60b270653826b42cd94c11856d8305ae82315f113288fb8ac82309a30b4c875946be15811868294042d0230bcb0b5585b643d895011aff0954844ea67fe1baf09df82bfc327533af095f84121d77e186428a74aafc30c8514e98295453a6314704058302c3f2a32a904248316c10e2170b1c7782e6c3c2575e1845e82af43bfa16392c9091284e342486131509b384fdc2173533305fb86121e76610456823dc3d461ee30acd82a2c3cd61e0d0f92832943f6e0bb70642859d415ee5ce18fa98d30ad9c36e6104568321411ee1ea30b9a87b8c3d36099b0acd85c2c11160a8b0b5587e6c1636094b0f3589ff43c1a1675057b8243c61ce167b043382b9c2e2e169706199158412ba08730fb98b68418a623a1125151586186615630e9e85f7417ba1fc90439877942e2617730bdc8318adcc30b0923309d986ccc21ea3153e59986115a08f6a330c22f4166a160304018300c2e6a1ee3047b8243c3cba099b0445832ac2c8a0bb70549821c410921e6d3430cf48417754861863085b8c2b360a8b04a5879acca420ab705088a0142eee0cdb04ed87c342e1a0adb0aed82cd42e6a1dbb045385e9c2cf608f70f2e874f42cea0af70bee87f2417620c6d057685e22e343080b0605876543f2a0a5519548243ccf820c5b052d82c242e16088b05c5829ac3d561fe1215098a86195a1776a150d72842ec21f0cae50c22f4180638ef1c51948843b2624a2a250d4c84c04215db0ffd8259c2c2e0c8511238243a81430c01065e8276c3ff60bc704b3857f458721fc30f4682bd43e861541061085ae2a6430c6136908a01413b615db30105b486156e65213c909548614aa67c0b290c5a2418aa0988bc90c83e4129559218f169448418220d2d0bbb544861a5a17770600832f4b44215db04ed82f1c12ce15fd0fe19208458715a2186428bccad44369c1061952886190a3e9f1aef54886197a08711c51821242ea63196b610c7f2413e21540ba10c32f4e5827821179b82632f0430c01161c9cb0490431db50f469408615ea1540b010c30cc2cf608670b8b880442e7a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b6a49cd04e4cc72089d1dde584e6ac7241398ed2822dafc7317050f2b94764de222904bb1ccc7e42d555639a31c998e61a1608b6a31cc22dc190a20e70aed96b6457017239865e9028414461e8304c65f0e6b3b27fd91bc28276c2bb617171400822dc3b4a37850bed87f6c3ace37412d6c8ba6280731ea33f6c5ff66117a1ff31954822dc18b60a5b0b2d876942e16088b054585dac15d61e1b1bc2830442fb609d70fed8759c6e822e99045692764ca921dd6acecc2274116d69d986788562293b32b7138ecc79d4185951d98472947043b463ef8bf6cc22b456e21dd71c5085cd42ed62b87236cc5c2c18b632a8ad6cc22b456e21dd739a485b8aa5b315db04ed9536285b3099d3e6cd070479b273c11cc0533663e7a74d9b51085cf2a9b30c010470827842a8178d98b8687c343b1215890f60832843d0160d98fe993d6410657f598fe996d6410656f5985d1825329eb30cbd06198554c16a674c0a3acc276c500a20e6adacc32f4186608930b89857f412a60872a1acc5c4c72a17d59865e8259c2c2e1fd3041982d4c5e816559974c8de14a231795990f48286c2e1649598f4d82b8ae2b30c49045e87b8c3d361d9b0b8585a2c3a960c2b06758286c2f563ad10664856e42aaa6411063487ea45fbe0c7cbe2cc30ccb4321f33308c85c7c3a7e15cf0bbb8275c12be173f0682944643c5a08ad0b1f9fc64ad32282117b382004189208bd0ab285b943ade0ba30f7187a6c13361d9b0b858222c2d161d4b0615833ac1436092b0bd58eb4419921555050a831a43f5215b916aa9904415320c7d0f4087dd42c59569986008330c6ece1fd50b548f85c41ce15db0b9d832ec10ce17170ee88fdbc3fa60c170f0b82b6c17b61667040389ad43d7215a10aa082b4410b25fd0bf8cc3004186617e50eaa822542be64519066187f4c182e16170f0b82b6c2bb60bdb0e9d832ec581608070f548774415a265198ad087ae28a332905302485b8c3b36168b0bd58e662a23330e715c058466195a3cd929e08576c168e0ba70433880442e7a09a905ee8ef7ab43368690f16830cc56e20cad0b8f874fc2eee173f280c8330c6ece3e1710739cba42bb608330b8b920662e260872b80ccf6f415c55019861996f2441ce17e50aed85c5c10e60c733cf455fa63c6609330a9987dcc146647a93434878b487d22b713ef450fa6195a155ebef4c32b4115a15cf0bbb858fc12be7bc92e749e7a6c0920c331bb38f85c41ce15db0b8b8341410e616e31d438766c3b26168b0bd585554e5d217d30f89875943add72e9860b8785c15b60bdb0b3391d22b9d30cc32d348dd9c7c2e20e70aed9984415ba50e9326083414b2d27768a874c752c1696170b044582a6c2eb64b690b795dda62bba6d69054585a6c96d216f3324482d6a96d308bd0ec98560c3fa61dc32644877f453416d69845e8566c3eb60ae3103d87a8c2b060c7cacb4c22f41436161b0f0d85c2c11160a8b054d87a6c2eb6174b0571993043d46207b0ac18770ab4d30b053534cf06494d36489050d5c9a6a6221e52a934c31241436161b0f0d85c2c11160a8b0ed587a6c1656174b0aaa8fbc415c56869a8848576c13b616870fc38259c2c2e7ec937d4c3004197a1e35049a8fca42abd47a98600832f4db9208350f1a824d43a6a0ad70abb87b3c108245a90f1682cb45222085105af516a618667ea928848e8d442ca15db043982a9c2eba0c6cbf54c3124115a0b5f29c4982a4158621e90b0d8786c11160a8b042d85d6c2e960cc90f0a8577440f67f89060b8585c15b615db0f5d85a9c2b4e6611061e825b4be521e52b054d9f241a0a6b28bf94c7a1464d15f298b62858242fda1d9332c485bcc45a2175b044587c2ad6530c490b718a084750e2e850f4d8266c2b361d9b11688764c11e60cc90b858222c1516168b0b2582b2c17960c2b0b9585aac18d6156b06758286c11361f9b05ad824ac1636094b041585eac2aaa1565301487f54b05279490ea894c4414d2162d0f29875b45b7958298ad7856e41a2a0bef1e8791822c0530c330aa382d1c15b615db068b8585c5bce0872b3e4c265419e63a86bde4c5f94b7930c331bb387f543bca0873068b9aa442e2d7dc9a2e49d7243fa96dc9a8648c39ca21175c986198779413522608a2e4c30cc2a8e1f47056d87f6c1a2e0a67043985d743e797ec98600832f418663a3510b29742410e6175d0ef287cf42f4e1fa7063382b6c3db60bdb0ebd82a5c157615a9168b820c47a9238690afe8268418721e853864c5d4c124950c9ab248305c2c2e1e17056d8576c17b60cdb0b3382d1c8e9308073da4cdd04991226b525a4d23043d717349845e87a6c1336170b0445833ac14361f6b0616879d4ca930c7d0f518e282f2930c49048288d0472423a870f4d8332411e6170b05b88754471d14e49858282d84a611564986198558c6ece3e172a448576c1976094705d382b9c2e2e16973308821cc2c7a1de50fea8b45c115a0c3d0b8988e84714a0a9525c48318ac09316552024cba1475a17f898661887a43fa6161b0ec98222c2eb616f2a3c4c346c68325b8984c59ae263d1622d0a5c4c30043f227c88a9c4c5954c7133ad10ea585d2cbb13170b054587a6c3c3621e90b71596262de6598919d882d6ab3130801062485bcc2eb61f5b046d8222c1516098b0f8582d2c3e5609ab0f658332416e20a690ee282a24ec221f21054290a262d621e80be44cd61c3ba21d99190253226182e2ff32c44552263ff65490b244c5c2c3d36788985d182b8ab1130c01065e830cc182e1e17056d82f6c2c8e1667068b8201c10e61eb904dc877943faa0a953584c776417b240c0b984c2dc42b115309941085b8c2b36610932485742618662a2910b2821cc2eba1de50f9e87f542f4e21a5056d8591c1529510993fc830cac21335892f2850426746a2748bf04c558c2cf60c8704f387f242cc61f150ffc5182618020c49065e9abc43c6a1d35058f8337c2dbe1ddf041f85df42b5e1f5f051f8342cf0e2098f2df88576c2f760aa70fc4821243be2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f70507858041a026f150584954843fd20c8506829b4845eba0c6114e985cd43c1a090f068587694ffc2091d0b3a82bdade2b0ab70bf485694d8f15715be4283184cb0a0c85060087fa4e22a1e4104a0874c4166215c904078783ced0a16b70ad282e243b760adb068b8a004b0f20d0eb88ad90543caa32a914108316c14b6165b116885c2c11160a8b053587a6c15d61e1b0400822f460820c7d0f3a8783419c61f350fc699a143c4271d8b20ada0542b4a1da53b428793ad02b0cbd0619947942dfa1efd0bf187f8c3b661f370fff8342c113a17d3060b8245c15b61fdb066d831ec10f670053b428593afbcb1f3b065d82b6c2bb60c7b0bdd92e42cbcb08a7065382b6c3db60cdb063d82eece00951e5860097394148216410b8887c44179215370ee887cec19760adb0aed8599c1a2e161714009aee4196d42e585cc8a87c2ef15ce5a7b2828bc19be1d7f3fb255396193a153d0bd38219c18ce0adb0aed82f6c19b617bb055d885e2fecb76850bc799e143efd4f65b35295d92eecb089d288c55d96ed0a098f0b878313cfaca0d0b0f2752d963bb21f5132d887ae414860a04beb2c2004117a21450f4d8266c2b36170b044582a2c16160ceb050d8226c18b6092b0fb587fac1636179b0ead879ac8b4a1e0d0b9a87cd418fa668504c18e0743c420d210b168310c185a1733056e8764c3f1a178d0639909e4b0cb0c330ab182274e5f237673d488839c2bb60cbb047d8781c190e0a4704338279c2e2e15970e9e821cc2aba1fc9193d832542aca17f30b398798c1a265db90ac282f928b4b0801045e877d416421e753342831f416821f410f518780c2e9a0a731866834142cf166a5865e830cc16120c9d2912833f415fa08a30551875f43d660bff068588514100208bd0f4d8266c2b36170b044582a2c19d616eb04f58286c11361f6b0ff582c6c3cd616ad2d028576c2cf608673892877d4164216750f3a99a1418fe0c7d05a087d043d461e030ba68317414e6165d0e9e820a4441171258400822f43c1a17350f9a831f4cd0a1e210690858b418860add1add874f4120a155d3078821baa44b0c01065e92f141a16090b140091114990a0d17058b85c5c112e08f9056d87b6c2bb61fdb0edd827ec12f608490fc482ec4be221fc90420825f42efa15f1051c91bc2978b0c01065e93514126a1d3526e293e12bb8b1f630fc6830b29b8b0d052ae25d716182e17d2aae2c2004117a282117ae85b8c3d36099b0b858222c19d60a1b044d8316c12561f6b0ff582c6c3ab674c50efa82c843cea6685063e82d043e821ea30ba68780cd98b0a731866859e2e98b0801045e878342e6a1f35063e99a14497a381d0f1083484185a17330b168310c2f1a0add0ec98e28c2ade17650b398284c2fa60c17183182b6c17de16a71e39857b43ebd4d458600832f4b88a6785068c82c643efa30e9068282fec100e16e3056d82f6c3d360c7b0fdd85c2c10921f890b75827ac176215710b5687f243be237fb04178764c63d15c45a2229c6c2d88b1d4b062d82d6cf3f154458ecc82e443ef144458600832f41a320a2f0b9782abc2afa1f7d23788576c2e2e280127c2c3414777977858ba087d0412896785868587674f5223e1734829d9e2970b0c01052085c443e2215370f9b832dc1a161d9d28025d61618026b09065e59616186616650f3285b3c163e179f052f87fa4190a1e5f0685876943faa089d1bb35da1645a20d05141059a161002176114cc87a02b50b1dd90aa05aa162ac62a1f0fd15ca162ac617f9060282f642cc57c8586829b3e2b90b0c9d25c85b21640121f3aa642c3004197a2801068b85c5c112e0adb0aed87f6c3e761dbb05fd8229c2bce097b04248c3a417625f11043887f243c6a1d3504be856bc11a215930418878f410d97d05860b8585c15b615db066d8de147301650598aa855ba8a0b0c330b32879943fa96905861982e742f3a083705178337c3afe177f0e9e85e9c10ce0adb0aed8336c6f0a20e6ad02c276c2f761fe70fc4821246fbe15710fd897c4418fe2381063d859d42eda1ed3056d82b744a0d68058ac49bfe43b117005989d83002a00b1dd112888839a800b15d92b085ffe63c9e1fe138d85bfe610020c49055885ac4566167f984ae85c4c3cd97bf98f8a823442fba0b690ff68554cd22163f98aed90fe612ce37413eac577e63ee673b8b6fcc7f84628e1788bafccf85cf5227678b2fcc7f248bf31f1519ba5e7e618920c330ef685fb42fba0bdd0ec987f2410e6082906398332477761732ab7cc31b42c7a1deca37cc554c17ba15ecad7cc5c5c2d2e6d790fb15cbe613b62469233c58be610020c4904788af42b9f323d10f405b3e6100208bd141093de465520c5b0b2d85c2c15160a6b0f0d87c342e1a17350f9a831f416ea1e80a7bcc2004117a2f5d0f8685c342e6a1f350f4082dd418fa0a1b0b8587a6c7d917d7984ed8de12baf32f5d343c5b5e6186616a30ad185ccc3ee627853718821cc3aaa163d0b8985dcaa2f308010f9a8330419621d4d0aa68568c2cb9767986008a014b0f247b8a33cc336c2fb60adb0fed8305c3ace6bb8a93cc305c3ace4cb8a13cc341465797c798b86879d45b796c798ff083274b0217479941088b44c8f308010f868f3742e1958798ece8c51ad0f30801045e87c342e1a17350f9a94ee2ff730c010ff08caf43b3a77b9bd488c51c7c2e47b99f4f87e2470f21fc8b5dcc22746e827f58b9dccf6f43ec553b984ba98ee63cea3640a1dccfa7c73a61f88aedcc3004e97208950fea827943f9208d119ba82da43ba245310abc8a342a37323070fe4586e610020c490b8087c04110216110f08824441a220b1104648765c18ae1757056b87f5c186e1e37059b875241a0a50b8a65ccdd04c1b174b98619821cc4f0a15e50f8a92e243f9168b985ee822542aa617f2a85cc22f43fd27c392a9c87fcc101632a9045b8296c2cb61da5044582a2c15d60c1b0f0d832149a7208ad24ec8775c80720c7ca69cd0b64703e09d6aa9cdf8e4c272081d249c8275c133a) (ReplayFast.packedGroup 6 0x16670afe5b0b618660bb3060894cd2a85b0a730b2e590b6125a16e2a216dcb04a9e9782da64696bd42bb637850ed28839aa05b1da517b3580b63cba1f3d0bd38219c15b615db066d8599c178e68b5217a5ef363cd21fc8ade6d51343b4a3d58a5e6c2a4c12e173cd84288a442a79b69cd066d8276c2fb60adb0aed87f6c2b8e0a2706138759c74721d8d15525a736180215630aa08a2143ea21f3b065d82b6c2bb61f070b7382f1c180a2c390b315eb3618021d310f988783c3cba1f1d0b5a831b457622010ae66c31f4d99b0a1b0f0d85c2c15161e4b0ba58d9c2f19b08013da687e5412aa32a9062d85c2c3c961e2b0535876242d820cc10f6087c3416c61678bda6dcd34d2995b4d8ed29a412d69b7dc11ba099562e69b0d2d302454d36165a6d34b1a6c314410c5434d8f9e8c9c42f4e0c67056d82f6c18f60abb22a6c20c4186217511ae85a53610020d2d3c908bd74588a1f0ca0a6c576cfaf17e4d8b3f824745f696e4d84ed87fec12ce26b51ba09d6143d717a4d8696825d42e196a4dad7a8de12949b0801053c82b0410f1624d846895cd2849b0d2d0b3a8bd742e196c4db17c85622989b0d2d30dc5d13618221f1eaa26c30443b9d644d8edc85fe2889b092d0b5f5e13618660b9d0bce827dc145e15a52a725813618025f8d065e5fe36125a1dd6afc6c346458916f8dad7a9a2d29f1b15d5140089d243f123fd5068b5ee361866167b04338bb04173a179d049e58e36db1a21a514429f23467a96d8d94428bd14746a2950aac6c59a44951658d842885e444801798d8418876842a81698d861995a34173a179d3746944342a7a15d52e465ba362faa09d52e46824f2ad1b7a8d04ea954345d817a8d865e91434ae1a15d50fe18288c8781628d8bf4856943f117c8d85ae87cf2b91b78b504335b236178e4c0ca646c5c5cea19748d8600832f42b8e17c70fe382b6c17b61fdb066d8599c3f760c070aa087e24174233070f5c5dc36fb621540ab86d57d4b5ea2801068b85c5c15b615db0ae38259ca9e9630d86468571c178e0adb0aed8345cea1b28013fba5543618f66bf50b3d51436b5ea720cbc86c7e843d71590d861985b3c145e0aaf1b955443618660b9d0bce828bc3afe177f055f874f42e5a17a7043382b6c2bb60cdb0b339f032e41b67f53fba9f7042bb67c0d85e39b3d2b81b08050baa85812981b0967367a5d036178e540d8b1182232c81b1f07044382b6c3db617a7053d82c5c99b1500d850d8786c1a36170b05458262c3c96174b0f459a012cfeb0bd514008345c2e2e6bf5856d8576c2b8e48b4a9fac32f4186608930b898d5a2bbeb167b04339af043e7975f585e394f02abeb172d3ee09fdd4b5ea15db05e3953d293eb0c33041987f4c2e2634c8a0fac30cc17ba17dd043987f242e2638a4ab7ac5ed410d966f586198782c14160872ad7ac276c69e215db0b3d85c5cd4422010a17ac5ad4747237e2ae7ac2694a5216cf5865e943d4660e54f58600832f4131a1e8d0f5a826d491eb50210afe5c3d6eeea1d5ea87ad82d4180160f58b3d946e281eb17531c8c5fdd62cf608670b8b9d36440217775864299dd2aeeb1d51061659dd6f2ea1e8f0ff083274d6eb0c01061f91d64b0f27a910aed87e2410920cbb1cd98e3cc7d2d55758656904247dbd4575862e874f2f2eb42b504af901d4101632a9061f8316c14b6095b0b858222c13160a6b0bb582bac18361f4b323a82074183a783520ca8839c2bb6086704169b1d615ba1ddd0e9e876a4731164758624878343ac61d4d04a682ca41992082d303ac21a418594075861f90654e76a0c4923da85d7cf76a170b2d5a51ed6123a49b4bddac33ac18b617330b6e8ccdae76b15a3044e82b8c3d36099b0b858222c19d61f6b0616875343ca20a912802566d61116099b0571526d6832a7ab50b85833ac18b633370b9982b743ee630e72b5ac30cc10ce171714dc5ead618925ab58bb585fac17466f59295ac75341652165ca15ac27d4195a3ba530108576c13b60bc7345a922d2896b2b813c5ac576cb16b0bc7245a5a2d6bd820c00a45adc8e47c0970b584a9857f2a16b0a5d0b39582d63dc217e10aa05fcd62e160a9aaf9adcbe450096f358aed9f5629e6b15990572988d2ae6b09e50fe459cd6a2122690a39ac5e9c10ce0adb0aed831ece66b17bb2e4254cd63ffe2fb51fc98585afa6b0cad1a5a574d6195a7cd8b69ac2004117a7935061a8787c4fbe1f0cbc9ac2004117a70d5040c83064143216190f0c8295c3d6e15b704678333c3d9e0c2f0b17834bc115e1e010f5e856f4190a5fd4b11ac57641a2a1fd50aa382d1c15b615db0b3387fec7d81443596a88792af06b0c7b0b3d825ec15b615db0fed8305c12ce089735dc57f563fd277d50ed285abaefab7ed50ff98202c18161d950fca82954655216af062d8296c2e16088b053582e6c3d56085b0b868784c113a72f917f78de142cea1fcf062998756b9c209c50ba75fb56cdaa16aeaf6acbc14129d6ed58600832f4a88a4b650aa059b561a164195068282e8c5a0a1ee305ca85e543aca1f6504cd8566c113a72f9044582a2cf5220a4b04a5826c43b12767905875c356baaa15f70f4f9dd5281ab1563068b8bde415b6092705565dd561a0a5d78abaac20043e6a1e810f4e85884628e39b31f4b5cd563b76097b2e4258d562f26275ea1aac22f43cea38ccaeaac31242c727e950bd287e9414ca1f57063b859dc159e091f0b4f8767c10be094905a4854ccdcab1fe9064283414bf2a165f068587694832a08012bca9a1e42cd61e6b04b58222c1516168b0525824ac2b36154b1f648295412aa1d8905d1821e42d8253950b4c826c2ff2b3dd90ac357e5618c2165f0ed299e54af2b6785054759e5645a20b0b3dcac5c2cb72b1e9b10a05ae563f1a0ce2a5cacc10418f9739592348a002a72b0801045e9a1e414d6096b0b8585a2c16160ceb040d8286c2a961e81063e8562411e251958b90877745fbd4195b97c8de12fd2b0801062495c54146216310f18824c4172e09b7053b855dc3dee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c0b246089ad2b7fb0d1510545aff62c421e80a5fec765cfe5a0cf6a9fec3004171a60dd05928215414aa0b952626959f43c8209410e9882cc42e6209c90ae4859dc101e1e0f0642953f41a1e0d0b357e85adc3e4a0ca5043b92bf42f6d6afd8ece9b7e295fb457d0aed82d1c2e2e6b7d247e8308c3f32792d3fca826e2a9fb0c610ff085adc194a0d0f38be85eda91fb0cbd0afe8599c3cce0adb0f6d8261c2f0e477d0f1287f543dca3368a3bec30cc3aaa171519f35adf618661fd90ba985f0c124a0b87056d82fec182e0cb905e987c4c3a8a2948a2bec32f43b0e1f8704b39e4b4ca59717d86968bd74849a1f0d0b7b82cd4123a1e5d054989ec2acfb77bd0bd28235c14ee16cf058f85e7c14be16c93e3e909f618c272ecbe3ec797c18020d0b0642914142a8e0b470ba382b6c2bb60bdb066d874ec2cce1ffb055d8a21410620ad10ad08f02aef7b47bd0bfb8767ce77947bdb0de8283c10be73bcb5decbed4596a3980b9dec2004117a0d2d203689b445eba1e9b0b85855ac1436158d115e82c843cea32f1063e82d043e82324cb0ded72f417aa0d0b0b058242c147e0c01061987dfc10e617170aed8276cc57a17110f88948b2c57b7cbd0f578de12f97b471d204e572f61866533d05ce85e74106e0a2f066f82cf42f4e0867063382b6c2bb60bdb066d8599c3ff64b3d0bc7832943efe1f6f1ba0832146f0a7f4104dc52cf6a9b20c853c2654cf61802503d05849d4f42c820c850ff092e12ea7b783d249e828fc2cbe0c850ff097eb4fff1493d8600832f43b3a4c8d2d7a8576c154e443d261e878d43a6a08410ac285c94190a1fe10f2e821b417de2165151485c4c744a17b91dca530f6887a156f064287f8446a9443daa6c92882f07b0c01065e834645c6a1eaeb81ec2e4c1885503dbdee82adc151e170f04c787e5c1a5a67dd0630941b2cfbb0c853bb288ef2f7bb0c85216e91b74991a5af50aed85aec3ff60aa70600832f493ba1e350e9a827f41702097d051f9cf34d6d949dd869697b743d5e165f04878de1477795eddb5a6826dc159e30e917ae8318483d946dd8600829042c8217110f88832dcb2ba1fd0b16ec2274196d42dd844e8597c121e0d2d1a26922b2e9bb2821116855376180209a1162851376124a0a250ae98774c3aaa0cb93fca87d12c1bb4c4d060093974df3a1e4104a0828c43a620b310b3b8203c3c1e735d06858343ae6bb0d0f0682975743b3a4dad0b5b57576190a1da536fc85adc1a5a28211168963b2f2bb0ba50bc4565763e760cbb055d82b6c2bb60bdb0b338345c2c2e0c67162a5397618020a410b2085c443e221dc905e482e5c3eae15370f9b948b4190a1fd1065d8576c1a0a405d242e832dc3b4a20e7048e909342fad485d865b87694970a4b2d0fcb5017618c21fe12c7687e5adf3b0d0529ce85a7c45361f7f25ce909342f7e091d39ce52e76ebda739d864296d32a73b5c9d0bd282b3c123e1d9f042f9a6748b3a0a8f26d69a9328b3b0b092a6c9b6b4b5e9699da8ce82f54e33b409d140054676bd3a0a8f36d68569494415e9d8600936b4b5ea4c8d3ee08576c3ff6165f064290d34beda0b5d0bc88a5442a82532d041857276a63a1ff30aea82f541a16160b04859ec7418c21e5f238e98274147e409cb04ec2ffcce39409d868b8225c6a120adb0fed87cec12f6454cb38ec7ffc5001471d8b9796432f63b090f203656c762ac609cd31a687b32e63b0ba1051c54c76186655ed06309d7b4b23a16650f3285b3c163e179f052f9ebb43cbd591d8600832f4c03a1e350a9a855dc3bbe083f39e69323452a215db069685eec2c2e0c850418830c418a2282111688263c2b4a628d13a488ef42cd21fc9063d8d14415b6774104238289c2fa65d2d05a282f92c03b0cbd2ff682bf4dbd95fed8600832f4dbda0919068c82abc2afa1f7d26468576c3ff61f670ab18321461d20ab90ed28788adbdb0c8529b6537b63cba434cbaf6d36b4ef5955edb976826dc14ee15770bfb8283c121e61ed26d69beb2c3db0c853c16507b62e1a1e75377657bb63fc234b4b776c22f45a422dbd323c886e4655146ed8ece9ebb6190a1da50fea8fe14a05972ed845e901b465520c5b0b2d85c2c15160a6b06458786c1a5a170d323c8d0f2b1db78cd27b65a3b65c4235511bf05c3b6117a09a30b3c8f6c4140625f0afb6c30c46d12434ca7b6c2004117a0d2d17ae9a4b4e8f263b90b865adb63cba3ae125e6831b2a6db436d0f2e87cf286db17a7063382b6c17b60abb21565d5b63cba1f3d0bd387e9c10ce0c67056d87b6c2bb60bdb066d831ec2c4e17bb055d953643d9a1dcd2e4287ed410a21ed52656820c294db426d2c36953642b4a5c84a136c3004197a1e350a9a874d412fa1ecd04e6821b418a23550ac36c2abcc099686d96e2826e290db61b905968775aa0db1797055b901b61a5a2f5d3e3c57eb6875a6fad848787674156d77ad863082274db5a5bad064e82adab75b4bad064e85ada975b1f7f0f27832142b4a43ad86968eef2fb5b0c950fe4576b6fe5a1d8eb6d6c3274151d4dadb2d6822742cbd55ad867887b12cb5b79ad34d6516b646920878bcd6c22742d5d59ad96e88caa2d35b71ad044e877fae35b7ead0e9b986e4835b0d2d04eb5fab6dd5a089d0bff5bab6113a74ad045f5dab618020c33066d831ec2ef60d172656855043f92087304048a882855b08310618972b62f2208512656c9754180174ada456859842ac2090f061f82004c65a1e80a456c5874849a1e7ea856c255475a2276932165fcb6165a5d54af96c7cec19f60bfb0618822e43d720851061185f0c72021658a596d8cb445a1732d8aec90cb2a65b15a13e9658cb61a5a2820a196c34542c497d2d8ed28f02aba5b0c330eae875cc3d99752d850387c1cc899652d8afe87f64e191792d8fcc8324c1989692d86968bd74f499712d865e829f42e8616590ea282f4abc5b0c850ed2995646e8209670eb38576c3fb62b810bed8de12945b16230ed287f4aa45b0bd514009b2143fa17c2d8fd087a32b85b) (ReplayFast.packedGroup 6 0xcbb0433880443f76173d042482aa463517433a4e987b54d3a60cad38195e0ced9a208bcac19c3004beda4e9321a65c0ce18220c01065e8bccc2bb609db0ffd82f1c12ce65d333e9c26343d1a4bd3061087a0c91e94bd3860090f4c15721fa10aa050f4e197a65d304c687a3415720bb52ae9c7d0c2bf965d39983832f28ba71f3d3ce9c5cf412ba21c8b4e9c7694117d49d3bd4983414e52641952b695074e3d36159b0b8582a2c1436082b1f0c55b4ef1a6080b06059ab4ca526171eb569d134c2e660c5b0b8587a6cd9a542d38ed7858fc3e0a77e2b669dd24cbc5a1e2d0456885042c7d44d3a949874faf1a70c852e9a85c7c3a7e4b52b869c9f4c6fbe1dbb056d831ec2ef61fc90f8a823442fba5182b3a9c20043c420b210b1656d4e10e66b538ed18e9f296a70c492f169568cf5221e2d04568563c2c7e642d28568a0843d36099b0acd8766c2e16088b054585a2c3a960c2b062d824ac3ed6179b0ead8252c2f567d930ed48332484a668533929c56e4a4a70ba30fb28933284a708010ec48562419620ab1317c87a043ade1e3f0fb8973842fdd685385d183124bf264d93052e85ca47b622904afc9c200418921e810490855441a421e8910f88f6a412521e290558858a4416270ed06895f64e3f9208292bf49f1629b270801046082d042e99659384ed8576cce6a2691044a8afe293271e9b0acd85c2c15160b0b050d820aca5823e18a749c2d74159a179114a89e63419197a93842a829543d2a62933949c22fca5270cad308958a4ee92664932ad18563c194a0a930eb75d24e195a0c853e6c5924e2e3e1d3f2f16878b4115a0c852ad1858fc2b1e642d0f92832943d3617ef0eb785c2cb8260c5b1bc29dff42bb617173e8985f4c3c2e30c314d05f44e18661d930fa98754c3c7e0873148b91c0a8a271fdf0b9f832b4c2260b55066a9ebb42ffd611386428304489697e1384fa92b8c13c61d330e9b85cdc181e160f06578317c3fbe0b7f0aff82bfc3fd20c8528095f04e115a4c8cae09c336c13b617db056d8576c3fb60c170b8b8759c6e8208333e6087f4aa0270d053ff18342c2ffd7fe3b1f185ffabfc716a306715bf8e2b1244350ae25df8e115a5af531c659f8e1976167b05a3983c43f9208d10f8a8af7c3ba163e38ed29028c149e69e3063088b44b5c60b0b0f16822b42e165b950adf5a78e832a5ae30f16822b42b7e2141040087a6c2b36170b054582c2c3cd61f0d3d268aaa2b5c765ad288c5ab8e115a28a4a571c22f4ee460923069182c8c2e460b330b1b824dc17ee1ff7059782e7c2bbe157f04ff85af4137a08ff0ff483414a4c6271925b1831849546084f116882c2c2e161e9b06968338a96c75163059282954172a238904cd8222c3b96092b34b18213c154a0ca53cb1c21e4949a0998b4b1dc58cab466162b8b1c342c3bfd5163a0b1877fac2c71fe12a515058e100275a30427834b419c61e9b0acd85c2c15160b0b0ea58252c3cd63ad13c6c5498e11f265a30ff98765414aa09550eff92e8c3b4a55a3042782274e0c60c8520ca94462e0c71e2d04568338c3d7e1e9b04cd8566c2e16088b05458ec643ed61feb04a5945e43b114ba386309d68c109e22d11690832143b4a1e2d34d694462eb470ba52ad1c3214814565a391c487a6c1336159b0b858222c15160b0b0ea5824ac129666a3063088b44109e0c85255159a8e190a5f2332518213c3fc24aa38ad29028ca94662a394008345c2e2e0897056d8576c3fb67354aa51c34b4657964a386248eb442b121d891e988afc41252162905968be1a81470b090ff099e12be471e9505ca9293476317723bd81833fc2dfe0c37051b857dc3bee1e2f0f4f8267c2dbe097f06828321484fa79230f7f5d48e18020cbd0fcc85e64ee197923a5a187694e24569238fc48fa7cf7997123b9e185da42faa0be9304187e3c18f6167b0f3d9ea4415b615db05ed82fec12ce77fd372689ad46e821fef0bd79fd043fca1f25047787594a04622d105858a0847132170b05b18c212a04757c30aaa8caa418b6170b0f0e8792cd3b21fbeabe1c76ac1756170b054582c2c3a96094b34025cf0ebd860b8d06969b70c504222d139765b70e3f1e5c430ff999bd45eba72ed136887a6c2e16156b0ac688af42cea1fbf0b8e8f1dabd8716bf29a682cb4504222d10fc78558c5eba6f430ff982354cdea642d25418345c2e2e40d50f4d82b6c2bb617af0b8582fec124e09673bfe834acfa5a0aad0ff78796410621fe51de25bd0eaeaa1e0d0b3a87efc2e3a7aed3d488fa7cfb5a6f50a5a1c335415aa16d528a185afca69a0b2d141088b443f1e575517ae878342cea1fbf0b8e9ea44628e43b8a8a1c2e3484860a5506968bd74e5da2821136888b443d361f8f0b859de0c2ad6171d0ac687efc2cea22bca121d360c16125c438f4e9de0ad8871563065d8309c3c4e0ae70ee88763411a21fc904d48779419520bcd04318a87c10b217fb167882882ef070c011f0b9ea44628e3e9f0fc487f2413e216690aa085e44a00943838aed9f60e13b61ffb04b395c0a9b071f8f25969620aab070cbd061987f4c106615733e60821cccd0670b4a8c1c77c416d16183868b8225c15b61fdb0aa3825ecc1061fd4ab41c584c3c056683865e829f42d060a39065c5aa0e2aea703ca541c7cec15760adb05ed8345c2e8e5c83b37a87f52d9070ca50f9287bfc11de1fef337a8d924b7f9588386968bd74e8f26e02b841c2ce43cf217f8b041c57a42dd21fc8bf81c5fe412f208b8b781c32ec2cf617173a5c55c0e3d72758504dc51c0e18e61732bd81c7fa498061e2d0456986e4baaa4bfd05af876fc11ee17cf064f826fc157e089f05eb9a40c1a160bbeb481c2efc3b4a5a0306828bd74b80674793a6e9b80e100208bd0b8687c349eda1e750f6097332b4070855052a8bd74190a7c032ed69d374f8f17c0385849fee2b8071d8f06429fee2980753fd25fe921b4fe5a0b5f0edf85f3c193e09bf055f82f5cfffa1da505df5fff6190a0bbf068590654eec977fd84ed87fec12ce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb0edd87e24e00a2b9f32b5829ead43708010624831ec2b4e7335061e8576c3b520ac91abd855a42a7615650ee882a4472420cc925f58255465520c5b052d85c2c111608cb0f4d82bac19c6082d33a9831343d0217410f9452fae1002319f33a987a043a8217b90b28577ae10020c01059a87cd43d0216210aa087ec410920c6d0edd826b415b60b26b0f5c7974acd541eb84b687f84b0561dbb05dd85eec3f76087b056d87b6c2bb60bdb0fed831ec3df616a706638329c10ce0807048b9e3acb25609bf2eb597552f1d70c01066187f4c10661f532c958321473021eb904dc9d5ace6d6155d0ad6858f4e1a61fc9051c877c43f421decb9b5c74f42fba0ced0fe482ec418d95d6b850e877ac4eba0beabab5c300418420c74b2b5c7b6c3b4e0c3cbcb5c7f84190a5004b4b5d97e43a79496b85fd87fec100e0adb0aed82f6c1a2e08670f0b927d43a79566b861997eac2f3a1f9d042e820dc145e0cdf0ebf85dfc19661d3d0fd38219c3db615db0b138329c19ce17bb0456994ac3efe0ba53a958212411261fad2d8e57eae180271ab0520859042e221f110648877242a6e1f37045687cf440221fa706338576c196e1edb05ed8585c174a1627067382aec3b9a1fd104429a3b2e3570c33345585b3c163e179f052f82acc115a1f3d0bd387e9c10ce0adb0f6d8576c104e0b270b138329c19ce17bb04d6994ac3cbe0ba53a958212411261fad0ec696c72d1570cbd285582bf4b25550abb995822b4f8261f3d2d7a8576c2f4e1fa70bdd82a9c15b61edb063d8589c19ce4a6cb995c7ffc174a2fb50b0b8576c10ce30bab695c58dc3a6e61b8ba95d5bd46fc1552b8f6d829eaca5708ad2a6c8845c3e79592b865e830cc19fa1f230651822b4ead9412b8456910aafc5739890e9e578aeac5617d30bee8b84c2c2d562b8be98305c2c2e0adb0aed831ec10ce1fc90aae87cf2c4570cbd063d859ec15b615db060b8259c2fa60bff0afe510ae190a682b0fff560ae4fa637deb415c342c3b4a6bbcb815c24b4a15a451905199e522ff970cf5061e57f2e131a1e8d0f5c826e43f420c210aa051f2e2aba3974bde5c585c122e27b50aed87f6c10ce087b195a50f2e197a0cdb0bed8f2cc15b61fdb0ae38759ce582098d0f4687ad4168615fcb8e5c300419b60c7b36105072ec8220c7cbf65c7e24100e6ecb85ed87eea9d97375134365db2e11aa16d50aea82f5450020d0b0b058242c89e62753068b82c5c2e2e1f17056d87b6c2bb60bdb0f9d82fec1a0e08e7044387b9c13b6096704839d62c9e961e4eafa5c5e6414121540a7a5c31242cbe0c1d0bff877fc115a6a8505df8a084a15a2e8532168c67c45a21e9b04cd8566c3b36170b044582a2c2d16164b0615834ac2e561f9b062d82d6c1996092b0ead8252c2f56644b0b4a9312c2c3e61f336c59f62c2cde0a150b0a833242e660a5d0ad1921ca98970c150b998568c6599644b8aaa93e2caf66166f2b819bb54db161db90ffc875943eca1e5905428e1129f170c490b0f987ccdb167d8b0b379022c2aa21d51197887bc419920cb105445f62eddaa15d919a85b62e197a156326b95d62e7dca409d0418830c43ca20a9138c58793a9317648b06245c62e1892165f060e85ffc3bfe0bbf0b37942b44da22e8518cf87a6c13361d9b0b858222c2d160d2b040d87e6c18b60b5b0fb585eacaf66408b3245c28542c2a0cc90b998777414ba15a30b16857d42e99408b84fc855543f725072b785cc67c7e6d4f0b845e990b43d36159b0b8582a2c17960a1b04159e0cc2a721d393a058276418fa09750b9a83432ea1741d313685542e1866216521b690d342e7a1d5d10e45242e117e0c1d0f3f5442e115a3ee4b085d90b42b360a8b04159382adc17400b0b375382e3a7215393a0582004117a4e490b718bd743d3649930b8582f2c143609d9063e82a842c060d0cba05c2004117a08430bac8a0845eba0d0d04e087a02e0170cad0ed29844ac0175ff305df5002eefc60bbebff9c2a4c17c95ff38ed29d24adfe71da50b528587aefe716c1065a55fce2e666c75052d8222c18355bf3865698fcc2bb61717140098082c7e70c01065e8276c178e096732e987a34131a15b50eda923d2f3e70c490b4a828542c2a0cc9285a85ccac3e74b4904dc507ce3ff609671f029974c96914ef38b3d82d1c10ce17170fea8dbe42aca1fc90aaa876a42fba09150fb995ad2f9e70b650aaa573ce12ba1e930e9e82b142fba3570b279c2b74510d44f38aea98a8af1e709db39ca9e5cad1e75b330aea82f5450020d0b0b058242c2e2e15db04ed91dcaeee7092d05df55dce3b320b9910cf51dce18020cbd29b9878d4126a7e132c9954dcefae67e132a2696432fae737853f099d5cc117d4d7385218598aeae70cad33fa555ce52ca5ab2b2b9c5cb4c619457385d1831e2f2e70cdb1c1c8d3c415b609691c3b545ce18b6165b0b8582a2c3f960c8b3259539ce2e0a20e71bb397acc2bb64a2d0f0385c5c98e54a73862485554102a0c15066485ccc14ba3e5eb639cf77c10014c738aec8345450ca1d530ba9876e4b7927e08b439c297490e709912ed987ca2a0e70c490b4a87d9411ca0cc91b748ea1ce4d24518abd9c7f942aaa1f6504729e5248a316bb38400830043cb217d90afc855042aa247d0aed9c312414921e290b14824a4196270ed1e588dfc2b3670c493d489f64ca05a1da90bf289bc419917eb38b8297ace182e1e17056d82f6c2cce08072b8151ace2bb609db2a5956ace168e0867100885cf418666735134882fcc4bf15cb3841987f4c19261f1319b4552cea1ea58b4b259c786cf06544b386008276c3ff60bc704b39c8e42a8265d33e1685ae2fe6709670b0b8b302de670c01065e878d4126a0c8d0aaf51cce5cb20cb8bd99c5c14b7f95b33bf0998ccc3b9e0cad2de687abac6674d330abb85ddc195a2f533089534ce18020cbd22899d0cc3c6a09352c99d0fa42abe0c8506088b8a2a267081106468b8a42b8e1dc705e385f1c3daa0885056d87b6c2bb60bdb063d8345c1276) (ReplayFast.packedGroup 6 0x15b91e5882a448ae57e278400855c42e421fed056e858b2ac4f32a93dca8316a8c4f4f4131bd9661c950d6a27a59d82ada944f1df133085c89e8f8e70270b338799c12ce0adb0f6d8576c118e08a7060b8325c3d8e1ea70b3d85c5c990d70279ba0999ec190a63c7068b85c5c15b615db05fd8305c13b6737aa3e3c5e9c10ce5bc7856d8576c2cce0d170b0b932e2c78f787b265c8305c142e16170f0b82b6c3db615db05ed8591c188e08073c635271e87f215db0b9d832ec2cf608fb0f038321c128e0b47043382b9c13ce17170b4b8565cf90e0c17050b8785c15b61edb05ed8336c3df616a70b338329c100e4346bc63cde14ef7626b530f99fd04af7677470e9e94f6c12ba155d05f28c9eaee8f17dd05ee9881ace8f08bd063e8770cfe6a0a1ab5a3de81c14c668b8b9a3c2dc4a68f15a9045882a22868f0c333aa3859943cca1e773d765d51ea28e4446aaa3c31243d36159b0b8582a2c3a96094b31c383322a28f0c010619874c416621f313b2382f74fbb57647ab5a8554c17d9664784569c3d28c8f1f2506529711ab48f0c33043995ad412ba1ee50bee87f242ce25046ae23c32146f0a26b51ba0987ccfe821e6ea223dbe1cad6a17dd0fe4832146f0a7b48a823c3004cff215a9185b85f0418e96f878600830cc3e66155305ee874f4a7b6155d064a9dab42fe6098121c358e1e15620a88a1c3c32f4190a37851e058dd04c3e677bb0ea1828e28b0f0ce31eaa8caa2b30f15390e9c8caa4e8166287062d8296c2cb6170b044582a2c3f9617cb0f0d874e42a722e19383d82762950f750b27855ca1e17ba1715192858a1ea2e632a929845f21eadf65706ae43c7f4c97f60832a643c300418664f07043995ad42e26095d24fa907d42fa60c230676821b414da1f4d0410831d29e0f155311f99001aae0f7bfb1ba08308c2f8616670f338759c15b61edb0fed8231c114e1ec70f5385f6c115a0c851bc291414840d79078f949b604119623411fb85c41e19d61f9b062d82d6c5fbe1e530b998caa42de576078600826043bb21659045c5e81e1802155305ee857b417da17a10b7a5881ec3761fc8a103c30cc2ac64007043994fd4ad6a095d0be985f7483ea0ced0fe48318c10da6f030fc88f63a800f155305ee85f4c3a7a53db0ad6882ec2bda08090b7a5efee3fa608330aa992fee3ea60c010619832148a0a787b265c821cc6f0a16670f89855cc16260973056d87f546cf60cfb05fd82a543d7209b92edc82fe42cb20bc10ee855bee18021d31059887cc4139215810bc0932e42cce1e67056d87b6c118e08a70f6387a9c9bb648fb227dc7f4c10660b530aa994fd291f717c30456831d42dea56f8a07dc346c13166b8936665bdee3b2a2d9719545ddeefab24ddb0afe82d4cbe757b7b8fa996dee152617d2b5bdca0149e754b7bb3e883432e6f7378506428891ac6f71fcb0b858316c655239f8b6bdd2cec3a7d4d7b868b8225c15b61fdb0bd3825ec6411597b8b8285764b7fa1f07044382b6c3db60bfb0f339974c3d714e7b8fcc8aed43d71567b8ff494a4accf70c7b0b3d825ec15b615db0fed8305c12ce0897306c509eec04215db04ed82f1c12ce68b53a10551ee13b641f2b23dc276c88f724693c3dc336c2fb60adb0fed949e2e0f70801045e82a842eb20d0d0b01831f2df770adb05fd832e2ef7737412f5955eeeaee60cbcb3ddc7ffc1a1617d3060b8245c15b61fdb066d831ec10f67004beddc3004197a1e35049a8337c3bbe0b5f32b98557af3770cdb0bed82b6c3fb60bfb0eb396aeac3770a952de4506ee15d209e90fe457aee2cce0807275dc26e4c3e67f410ff7823bc3fca3444ad5dc32f4566e392504dc5caee17061dc4a95dc22f417fa1ffd0b3c5f2ee117a1ffd0bfe8251299770c0104c687a34104225e2a25dc30043f8e748d0fed87f04180e09b8a85dc3004de763c0b3f9dcc904e6395f3b8f2185fb2de771705372653ceef67633571ba055cee15fe2d20b39dc22f41646158cbd9dcf1dc66ae4d71306c52ceeda7617570f1b822dc456a0d0b2f9a958eada770c33209d859943cca179f229dd84ec3cbd793b845e830ac19d60a1b0adc8bf7c8395613b86859ebb2827769db0ff0913cc80764a3b05d2958eee5f27835399a8576c2e2e47db3802528ee3bfe08bd0ad283214ffb6392d0f6182b0c115a165f0bff82efc18fa783b850d8786c2e160a8b381dc7a6c2cb6603b99549e22280776fdb0b575ff6e2b4a0c8538d85bf6e174a72f93c1a83214b0f27004a3edc76ec10f60adb0fed8599c122e6bb8a9edc59ec10ce7e2aa1edc7bcc2fa57ddb8439858f42e260a6ca6edc32f411262b8f0b365976e12ba163d193d8755416d169db865e830cc124608a3055185fdc1a5e1d9f0aff859f43afa08b30f5982ffc1a160ba520f5831fcc3d609bf0ff09f7948e6a5a5b066183214beb60cdb0b6d9136e15b61edb0edd82fec182e17e70fc487ae43fa60c250f6957d6e18026b5b056d876ec17f61f89042487ae417422540b5adc30043a760c7b05f39ccd42bb60a4705a39c0143f76087b05ed87f6c100e091704dc87ae43fa608330f6982a4c2bb22bc50bec87f143ba21541056887f543b320ac905f25696e5042651b062e855748e36589b056d831ec17ce73350fe48576c3b520a4705a390a6c3f120c85040083004189260f117ae859d410de3921066496e6c3e6a499b0f4087ec449715b9b86868850410021e9b04cd85c2c11160d2b0fb59566c3d020ba326c95566e1002155106908f4047fe209910ba65266e10020b350f9a85cd4e4221e81050985544d536319f0b16830b42dba1f8d11fb8a412d53732a9062d85c2c3f561e9b191050a6ee39615f10f34859a43da638a30642877443faa0b9105f25626e18021dbb060b87e2410921fb10bd6855042fa60bf104f887b4c3f92552b0bf351c6e19b616db04ed82b6c3db615db0edd8305c2fce167b0fc4821243f9217ad0af88ead2ca371d3d056e9446c19b62c97056d8ae7c70ed511b97ae859d4190a65e52ef583434d436))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dceb627d813ccdea5b8eba27d0f2c2c46738eb227ca4641065444f8600906ecb9ea1f890424823bc2e4a578eb027c345c2e2e0adb0aed8571c13b60967221655e3e54561feeb3c7c27b43da5478fa2c785f24b51d5b8f8b11876948796738f86429463c2b8e17c70fe382b6c17b61fdb0b338785c180e2246a2c7d663c3baa698cacc7d263ca21a7a8ca4c7c2f54d319718fa07a87f4aa31f0c013487826343d1a0adb04da82fecf21a1540ab47c54f42faa093ca347c2b6c19b650f4ad47d723c16ee0b1f06089f6ecde6617d513149ee32b91f0c3338878799412ca1e770b6785b2413661fe93a2683214c05a15d52c5a8576c2e760cbb05d38219c7b9e08310bc89f43c15b615c70f2e85ad42a7a0c8d29e69ff2c15a17d0f86008336c2cce690f0aa09974c3f8e15a10fed8301c3d71690f866d8599cd9e9710f8600832f4efee0919068c876dc3b02157d0f2e85ad41822720f0bea827543baa29653dc65c83e991a15db0b5d87fec18660c85045c857542b4a1ea50f9e85e9c3f4e0adb0f6d8209c2c4e0ce70ec696c746fc631290f39825c475e177f7860891fdc3fd27acca3fbc7fa4f5197bf7a04e8a004b0656bf78ff49be3297ef0c3317158276ca1ea41f2a1fbc30cc19b609db056d8576c2a8e171714008e3e28bef1da314825e7de18025ab33c798576c2f7615fb0ffd8259cfb06628d042487ae4c3e67f3aab7bc20242a8166f78400831243d4617350fb18266c2b36088b054587dac3fd6094b0f358343412ea1e813b3b82a2416e20cc9041485a443f926d810bee915d281ef0d150fea8dbe43f9208d1373b5ddde9aee4b3b0f2759dde18660c730ad1821cc2ce60c5d17fd5cdde117a4ecb045c877f43cb20c7d21aa8310a9aef0b09203b8597c3bfe17ff10f4965de14361e1b0b8582a2c3d36165b19549f9de115a788905df5b9de2fba0c09213b5d9de10020c490660832c42d620cc904f7876a4f8ed72778fe4932b42fba3970a13bd976c3a797c778619859ec10ce17170b4b94f6c3f920bdd1b7c821cc18e61e931a3e859742d46174ca03bdb4acd1e6165f0487877fc2ffe57b78400822f4115a0bbf1410942b45eba22d1231383214e26e0d17058b85c5c15b61edb0aed820ec17f61ec70f538276c12ce37852b13990b4633e1e9b04cd8566c2e16088b05458762c18560a1b044d8562c12561f6b0ff582c6c129648b7063e877f43d4617352765834343e3209750f409259ca14d48b784008260c3cea0d0d0f9a87a04de4e47370b10832941172752304f751cdec85a319f0f4d8266c2b36170b044582a2c3b160c2b06958286c1136092b04a59bc9c3d2a1f250b0f85764d766166eb89bc2004180208bd372b829543d2a0b950f928329411122e8532168c67c2c3e09ef0f4d8266c2e16088b05e5834ac14360c5b0ac58772c1256179b0ead90b5c18fa435506898260c1a1a0b350f9a87a041332162130eb8de142a821e7131eb8568c3c9a0a4d0fc685ccce5226d80b1ebd375c2bb60a3b133882a442cf14dd78624859ec10ce7a170664820a43f9217dd0e9e95ad418ba267cb0ebc31242db609db0f6d8576c3d8e1ea70b3d9e85c2dea0cc9041487f242fba0c092b5a8334c3fd942d78400822f4197a0c33055e877f42e6a0d0d053a825d43d021ed90ea09a59c92ae15fd0fec9f55c19b616db04ed82b6c3db615db05fd8261c2f4e09970b3d832e4e50e08730f72973cafaaf0c011bc2855049d960a0905fd82b6c2c760b8704308ef147bc149578b338759c15b61fdb05fd85f6c6f0a4ecab72bc2004180208bd21d39565c2cce1e6704b38759c15b61edb0aed87f6c3e760bfb0f53859ec2fb66c971bc282af43bfa1ea30b9a93b2c1a1a1f19053a825d43d021d4122c385504c85a099b0acd8222c1516158b0fb587fac1636094b24b382a242b82157105489c99c3ba22dc5328c5565e100208bd390b85b6c13b61edb0aed87a9c2cf66c97055e87a8c2e6a0d0d053a825d43d025e6722c3990b41336159b044582a2c3ed61feb058d8252c92ce0a88b64bc22f4ae2e080b06058caa4afe60c5b052d8596c2e16088b054587a6c15d61e1b063e9bc5e3cea3f3735ca83432ae2f08010624822f45d0a642d18cf90d543d36099b0ecd834342e16088b0b4587cd42b560a1b062d85e6c3ab617ab0f40831f4b3ce17093d0b83324aa8e1e2906898555494e617e52af39e7cc9de57a178ed482544a7b60add17ef5c85e10020c49045e8de14c1ce1e8104ba834342e6a59e72b138ba14c85a319f0f4d8266c3b36170b044585a2c14360c5b052585eac18fa63e70664826c412a22fdf0aee831a42e6617650aaa58f9e18920a490f14858a4796215551bf89579e2b461f8d148282bcc105959e78400822f495ce080b19548316c14b6165b0b858222c15161e4b05758306c3c360a89063e875c4a3294ae78400822f4c85a319f0f4d8566c2e160a8b050d8226c12960c7d054485c8411421f710b168310c11e632b2b073c200414021f350686829d43cea4e670efe87a8c8b0e642d04cd8566c11160a8b0ac587dac3fd60b1b04a59259c15121571233385a9c15b60bfb27659a59e3e3250a6a4b3c200419820cb10b6085d34a85a1e02af33c55c42e124666a733c22f418fa435519ac8786a8ccf0cbd0efe87a8c2bfa45873933c3124117a2e853216883d43d36099b0ecd85c2c1116168b0b2587e6c2b161f6b0ead85eacaf4e0cc90f7885a442b82174d050185ca494e557a78624830cc14920b710b0f8794c15a63a870ff6831cc439143a78bd387e9c10ce0adb0f6d8576c19b616c70b538599c18760cc7065387fec6f0a562732168c67c3d36099b0acd85c2c11160a8b0ec5830ac1436089b0ac5824ac3ed60b1b04a59bc9c3a821f35068690d543bfa1ea32765831d43e321e0305099829ca14f1e910ae05829e100208b106608cb643cd96f27840083004117a0cbd0f408588412ea1541068682cd42e6a0c7d04c1857f42dea0859045c8796418861d933f1382a242d4208b10aa8825441442) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d2b97fc25ec5ba552ff8bd38219c15b615db063d85eec5ba54cff9400913cca5b21716b27fc59ec3c0e0c8705a38d924c89948ff865e8558c12060c62b07fc330c43d20a1b0b0d8786c2e16088b0545878ac3d360b2b0b2d9a1fcfcee567f3abf859bc1a2a7d830fea8576c2dca34f8babfdf9fc79521ee5056d8336c18f61667068b987cc2ff61edb054b9f1fafcff0c331e5482b6c1a2e5b530571559fe6f0a0cdb04ed82b6c2bb60c970b3d85c5cf8fe1d5526df90fdaf8ff0c330fea82c542e2a1fc9043985d7415c616a30f4985dcad0ff154705a382b6c2bb60cdb0b3387fec6f0a61f2b7dfc2e8cf2b14fbfb22787f4aef7f0cbd060b8785c15b60bdb0b338201c9cf609b8b9dfc305c3c2e0adb05ed8599c100e7f41135a536fe3ee617330ed182b8acb7f6b5f045e96f7c11f217b9349f994fc142a1fe50b0a87fbca8f615db0a9d8279c2e2e1597245f85c2c3d360ae305fe8768c174667470b9985afc3b060a5b0f2d87cb41116168b041882bac16d61e511610522fe189208bd06198558c16161d4b06758316cc07e0cc90b999da7c18e61da3043982b8c3aa6099b0445824aca576674704c18760c3cc6162d056e85fcaca7f15550ed585c2c1a5647deb49fc2004189208bd0eca8caa418b60a5b0b2d8256c2e16088b05458262c3c560b2b06458786c3e96505f0aed854ec2e76603f0afc82e0c18fa52bb05489da7c3ba23dcf066485afc3b521e9135fe82b42c07f08010f288554410621dd10f4087cb42d521d410b2851f7e2aaa20853faf56f7e2f5e6f3b0aed859ec3c0e0b470400822f49c3e6d1f0b5f876e4174654df0ff79cb7c65520c5b0b2d8796c2e160a8b0b45878ac1916162b16aa856e43ffa4a4d33a387a042b060b830fb89bdeae5bf49590b858752c185660df0aaa85eac2d161d9b05715537e2bb2597b0f5c823443ea2364905fd82b6c150e7f28b06fccb34b36a092abfafc22f415c60bfd33a382e0c2bf21e5105d1820c43e5a16beb5afc78b4a6be3733222654d7e1802083106189a57c18f6167b056d8576c17f609db1f0287ae417823034b4afc20c4186216a9049687f242d7e17513e279493c2f226c4f056d85b6c163a0cfb05fd8571c182e5f2d0f6d826e4e25a1ec71c80859643dea1eb505465517eee3e17af2b9d8e48475a2505f0aed832ecc0bd505f854e8839ac0bf167b0b8b9fe7e18920c33334f829543d2a1f25065285b8c3fde08ef0f4d85b943dca170b0fe4821cc1a561da90fb98754c199245f73b4f8dfc43e3209b905fd8201c15b60bdb066d82e1c3c2e6bb30b128551417a5769f854882644479d669f854e8f85cb93e32a9062d85c2c3d360ce305d185afc3e5a744eae4fc30cc2dc6318514c287a6c3fca16150b8587fbc18b617330639821cc3aa64a2d060b8785c15b60bdb2f5d5dc7ede7615db065d859ec3c0e0c8705a385c5cc63e0955202458c7eda3e1db9364182a74ec3d6d1f8600830cc13ca15e513c29e6ec3f9267e30f79877cc14c608d10ee8914c42af215410eec8bdea9c3f1f2d14525d87e18920c331f0b939ccbd661fef2516820cc3b26157304398554c3de61fbf0ffc983c419e21e5904149bdec630a2e851a5e85552903f0c05050282da43cf21dd904dc8242417f60adb0f5d5dfbe13ea50ef04058caa418b60a5b0b2d8796c2e16088b054585a2c3d360aeb060d8786c16d655ef8ab192d0c103a0c1d3d488f85c41ce15db065d8781c190e0d270bdc876e41a5a7aef0bd78d5e48ddf5daf05565ebbe117a21410ac68338c13460c7d0f3a8fcdcaeea1ddcae77c300416121fe125a182074ef7164ef862882ab289df167b05a385c5c83765c82a477d1d6488f66b7aa877df84c103a772f0b5f87694cade576f337a9b5baaedf0d170b8b87c5c112e0adb0aed82f6c3fb61dbb05fd8276c12ce097b2d175b5beb85e1f8f060e95b3c3f7d656f8696952bc3f1e0c1d0fdf979bc3baa6083063d859ecf55e1e7aaf37d3abc190a647b203785ebc72423ad10bdc83124630a16e30f4d90fe46f0a7a910b858576c18b60a4704a390b3c2aaa17e50ff2828542c2a7aed0ff783324e59e1732a037d0fe46f0a37673d488576c16f61e07064385c5c2d2e28a538d7876e4bb5e502d3e5787c546ba25004aed7c30043aaa45af0f6885e44b50a17f8a2d7c3004a00a1f510aa087ed4d88571af8628906bcc49a5004a0d7c30cc3faa1f15044a9833a9d5f0bd5337a8345c2e2e1f173d57c2b6c2bb60bdb05fd8276c12ce612f1c908eb42f95f0c010fa8823442a82574f0fe4552be16120be9245799bd4190a1fe13bc1522be1a2e1717044b82b6c2bb61fdb0edd8276c12f6492ebb97c2e34165a2e850ed29c8bc17aa17d5337a8345c2e2e1f17044b82b6c2bb60bdb0fed876ec17f609db04b3825ecb45e712f2497d53649721712f8fc78eb44c25f37851ba089ad4de7677fd3fa085ebc3fde08ef0ff28759453095a2fa5179191c3f1d4a2faa6c9113ae45f582f2c6787efc183a642f0fc7570be190a1fe118a38f85cf522444eb217c3004190a1fe13bdc560be12da502f304198fe42cf5502f8642990b4633e1e9b04cd8766c2e16088b0b45834ac10361f9b062d82d6c3ed617ab376793b3c2ac63ad121fc8576c1976167b069385c5c155a787b1bc28d5e4186208310bd782a443ca257b324c59022add9f56cf2767c7e3c3fc24f3aab67c7c94194a1fef047783214b82637852e705cb3e18e65ce1041482f92859f0c490eb2823943eca08ef0b9983324b9c21f730ed49881ab19f153f0fdf82fa4fc260c1d0fc75833e3f920873046e90d62be9f774f0b5f5bd3edd960848a7a7c76943dfd774fa8a791d3aae9f08dd05388afda8e9f0c8539a7962d4d69f15db0b3d9820ae69f58b50aed832ec949e7c4f0bed82b6c3fb60bfb0ae38759c197a65d304c687a343d721eb52ae95453e3daa09d52d278336c2fb60adb0fed8571c3ace65d30b5a82632f49f1f5d0bb95693ed91a15db2527c32ec2cf6524f8600820c4cb1a3dcebe27c20c4b95a) (ReplayFast.packedGroup 6 0x87306829ad4cf2c5dc61840e9fd6338c3d3a10eaaa7e84103a7e1310f48286c3c360d1b0b8582a2c13161e4b0f4d85d2c2cb61e8b1d688caa445a290610b72823bda0c30ca53402641863f9234f9046887745bf421db90682b9283bf431563327767e867c2e357945d087f2411a297a1066183414efdd97a1861997acc10661fd30ab9821cc3aa615530f79827ccc1e2481f0edc62e862ac609e50edc91bbba7430c330fea83454112a1f150ff7821cc3f921f250414ae684103a3e171abc92e24e5d21713066e820cc2ee648ff06669f2bc3ba1b9a1bf09887a414361e1b068d85c2c1516098b0f2585d2c3d1631c11d6888b44e61181a1861987f8579421fd50bf283454112a1f150ff7821cc3f920c730414b4a84103a171d3f0987efc43d2161b0f0d8222c1516175b0ba58596d538231c0e950c3004628e48ef042487e247be608a910d36f28618021e9d18a3821243f120ca90fe48234413e21dd14a50c77047d2de4a18fe48d3e411a21e2d05718768c2e661f7339427a287eb8215650eaaaf484113ad0a0d850d17e445f1d0a186199f7fcb566eb810f16821cd8f82ffc106618dd04ab4616670eb38213c149e1d8f056d87f6c182e17db1bc2976e43b720d0505d1830cdd0420ac90b7285aa4a7b6088f0ee882b743ca232810b858316c6552793ade90c30cc1612a9210aecae485d7025c1304398de14bb7264ff0edc82f943ff209a97c90c77cc3a79b921840e82474fc260cc349e06a48610020c496310878c412620bf70607834043f6eae21040e9f84c43d2f1c1050d8cec44ff9ae21861996acdd70208733913bff0415ee0cc3060e9f84b8c430c33044e9f7fcb566eb810f16821cd8f82ffc106618dd0418467e130b338559c3ace0c1d056d82f6c3fb649c7067d82fec114e0c170f9385f6c14fe087f04d68de14bb721db906828a0845eba22d14410ba08617ca60f1054990f6b10430801060085b9413520ca93b03831b42a820b3525bd7ff061866878104f2826a47ede1db90e9e87f4c3be60c17060282b6c13a20cdb3f5971f0610020c490f08834442c6e1d3736958775c43d20a1b0b85878ac1a0a22d8c9e0c5765f8821eb905fd82b6c19b60a872edc993fcea5a1e850fa88234464d1f5c1861987f54112a1f15043987f242ebac1c106619f84c103a5ab34760874f353831733195487e4c7bcdf1c190f48586c111617cb0f55891646485c1c1df608de14113adec0df60c22753d81dec1bc3d8b25b3d831d3d1f0b8e67cbd665c86c760d271c733df6c18400822f410320c19050c858643c320857052b87adc2b6e0ccf0f67830bc2c5e092f069787cbc115e1e01058087af42b7a16af0685acc0419861da50682830cc190a1fe90696be50414aa1e9505caaed04129efb41058787c94194a174f0ea79a1fd030215db0b3d85c5c2d2ecf410fea85c54162a08730fe4831cc2eba28e9118285a8c8b59cf41861987b9410e616f9069582cac2e16088b0f4d8296c9b7dfb418eceb62037683d3810aed832ec2cf608fb0f038321c148e0b4704338279c2e2ee5410eaab3504161e1d9d6d8087f4dd7023f6f43c0735063e4a0ca50ba78753c2bb24f35327f795063faa9f01068ab5804161df941f0c0b4e042bb60cbb0b3d823ec3c0e0c87052382d1c10ce09e70b8bbf904161e1d9d259d7f90618660b097820856542f2a3ad10ea582d2c2e16088b0f1587aad78823785066d82b6c182ed2410fea83454112a174f0439827142e261d9305e9749063aaa8841048e87f3df88255ad0ba77f1062bb2dc40de20dab8d3201dc419bc28338419b616db0eed82b6c3db60bdb05fd826ec2f0e1e87065cba1043f9208d12dfe9c20c3b71e841856485b943c12bb00c420df7fd3201f0418619bbe042e9e0d150fea82275d7025c1304398de14bd661d530fe97be0717021565044e9f7fc179eeb8143c0820a4708a170b0f15ba4030f0372f920ca9faccbb727ff304197ae0618661de505b99a5ab17031fd5044a87c55c701d38184ed8de14de75e3818619859ec16f60b4705d38219c2e2e16970fe4821cc1052175d1c2285c2c3c961e2b0b8985dcc2d46a9810e9e820cc733e787b1bc29cba35303081d048e87f3c19e21e890458b06042b51e18184a7822757d01c1818548831e3030309db1bc29dff37d037dff05e7b52042e9e5c13343f8de14f52220e70aed832ec11f61e0706438251c174e09e70b8bbb2043faa156541408754c3fa60c170f0b82b6c17b616670403987cb05030c330439831cdd202234911827b2062e2a0b150fe499844e5d25c871ccf752063fca29f10b7c85c2c16561e9b04458296cc075d8818600830cc8eb21fe10aed961e4f5223e1704a3821243f1239b3658085504621609f10f999881b3e030c330ece91d65b60208330aed85c5c89de0d15044a85d3c10e617250f898753b76031e85200276c06182e0adb066d8a014bd65cb0186009944417e23cf8d980c34155c02080b0605876543f2a0a5519548316c14b6170b0445878ac17360b2b0f558216c3b4ac5010b8285be4129dc501c480831843fd2a9017700a6406179ee90185d1821e352030b0f0ece9d7e312031fe92ad182c3ddc020bcf29a682074183a1e130fe78314c832a61d534607b806ebfe7dfed700c7fa42c721da50696822752c01d6018f9285d3b2c030c4926ff83214fbfe0bcf700094d3418c27a911073944646ece15db047d82e9c10ce171723ffbc004129e297113688a494133625d10b858222c3a960d2b368885e6c3ab61ef90b7c8568c3ca21d510b4a9e7cca00a0cc905398344c15220ab136c07c0065a0a15653d7687c546cbde001860e87f3cf06a43f920ca91f1cbbfe15db288c823ec2e2e47ffaf6a903dc5a0a0ba30ba782e543eca1ee310b88e112fbff08ad35a6577fe2a8e5bc705a3537feab460b0ebaffc20749b5955ff868b8225c15b61fdb0edd9cbfad3ff0c3304ae85574481151ff84009b1ccef0a1e80bf7fc22b4b5ea0c851bc29c674aa1556ff861987cec15760adb05ed8345c18ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff11b91abcc33e63155f21f4944cb5e631ff11b1a73cc74e620beec798c32f4186616fd0f7e85f8c3fc667bad398f6cc43c5afd317d98c20d4139e6b74ed98d6acc400e3b4d19ea953742bb608310add823441a1252ff0f9e85cf417baf390fe98e80c56ba2163969e8ad4c413eaade1056b83415aa61b531d568958ebaa630c010624832f4ac761e35049a874d42aee08415a68987ac3ebe0b5f5568859d51222c631050d8786c2e160a8b0f1585d2c145615b96b18bb8c72da2cad0d718c568c2e661f730b6eb4144ff11d63185d885574109268610636718c6189221e913e085b8c50421e9b04cd8766c2e16088b0b45830ac2dd6089b049587dac2f5615b90b56b40c42b2a73910b998568d3062f8310664876a415e2c6d1134b85b9478e664110ab77e0c618920c29051485d3330630801045e85cd43e6a0c7d1e3989d7c3d01d031862485554102ae6d0d018c3004197a1e5519548316c2cb61e5b04ad85c2c1516168b04c5878ac3c36162b0fa5afb442b7216395ae8a4745a7a2563b0f1a824d43a6ab4d130f5a8f4416bdd3d1851f955d51b2208bed1e8c3004197ab6d105d88557410920bbb18a387b6c3c6a1d350653831b36ba30c01065e8346416321f81187482fec100e0adb05ed87aec18f61f070fdd85fe4c51a2dd304688342323a30c490abb859242a925575209d993037da30c49062b82b5c3c921d493695955d443d264c0db68c31258da296d18ed4b9b4619920991116c71b4618021fc96568859ec3f0208410aed9bceb55a343e912d272b463f920c7b053d82b6c3db61dbb04dd83424c519c2d1d66887f24d3fe0c7b1fdd82b6c114e47f0d668c30cc3e2a357b30c18fed369a30c332affa63448fe208730aa982f748df216a7056d8941b31a308a7065382b6c3db60c7b05dd8b74b61a3a351044a8554c17ba46f90b5387a9c134e0adb0f6d8576c182e1607047d8321c13ce53db0be9ac2843b520a930ab8855bcaa8ef35170888792d28a2170b0f2a8316cbbf1f3518fa589f0413161e5504ad977e346a30c3348a8834144f82945172a89a7fc3f920c7b04bd82b6c3fb608a7044b9206410d9e5518624876a43e2a08d10bee83324ad6a691105b48576c2ae20aa70544822c415626504c8a8c2b241052155d4e288229c194e0aa7522882b6c3db615db0f5d831ec2d4e0d170ea387e9c16f60ae70b4b95ad42c1217ed1fb7907d43faa48ff0bf287e442b5208b1662887954d88a170b0f2587a6d4e225af96e28cf7443e959c518636822c41a0acc51862489f0419920b710544a51463c9646d93c9069146114e0ca7055382b6c3db615db068b8285c93ea56b4e428c554c8df21fd3260885a9ba0a30c170b0b82b6c2bb60c7b050387c1c2dce65f92b5a67e4610020c49207d8562416e21f712e7c6de46131e1fe113a4826e42f7217450b2c61e4618660c1d0faf91be5e7221f3d043685e9c2e2634a8f9c8c30cc12ba155d26bd821cbc7230a1b0f0d85c2c15161e9b0b2d8caa4c8599d918bb2a9243db230c3310b28a8a441218d91d6f082c9413aa15d505aa833543b4a1ea537f988ad4121e08b70bff877fc3dfe09ef0696bb8457222c5e1040e83074dc16f6910f2a8caa418b6165b0b8582a2c3d361e1b10f488503ed23db1153488583445a20d0515c669a4610020c490682a244511221ec310f485fd41436161b068d85c2c1116098b0f25876ac2ed60b9b0aad85b2c3d16a4910bb28568c45024a73040a829cc1992174d055885a4476b1a4918400831242e661e13060a929cc16ca0cc905b88577562218891b2168a084f242319f0f4d8266c3b36170b044585a2c15960c2b0635855ac16b6092b058d85ead77c2155505d18cb33ce2352b504a669c46189208290aae87e4576237347066476c463a960b4b0ba587d2c2e16088b05458262c14d61e9b062582bac1936175b06458786c12b622d110f4822f43ec61da30f5185ccc18fa1e750bc983434c6aa207b05a897713722309551d6885d2c15161e1b10f49cd3312230c5b2ec48596b62230a6904a890a241511e111862494f6c3b5208d1066482da41562157105447b84618c237850f9c85ce419b616db04ed82b6c3db615db068385e9c110e167b0f0383415182209551954b178418b6165b040e9242c2e160a8b132287a6c3c3615d104e8887a42ff21db92ff187de31823638962f082074183a490b3e0989914177e15d104e885fe43b721f790b5182b8c3d36099b0acd8766c2e16088b054585a2c16161d4b0565831ac2ad60ceb040d8286c18b60b5b066582c6c2f361d5b04a5879ac2f5621e975f0aef862d2a17653bd885ccbd7c30c49045e85554cdee4a73040a8305418fa43550f09829cc19921ddd3785834341562084d0f946b7876ec2090f045b85ffc3bfe1eff0ff4834b41a0ad9e0e2f0df84c43d20d1b2dc494033b3c3e9e17bb08793bd3c3cae13f098330c43d20a1b0f0d8346c2e160a8b04c58792c2e96165b0f458eb44655222d16830827bdf5c260ff0b0f87c9481f61589317c879fc2c3ac0e0fd70c23545002160b21fb85c5c6f0a4382e570c2074183a490b607087fcc11aa16d514008582c12160d17058b85c5c3e2e0897056d87b6c2bb60bdb0fed87cec17f60d0704738221c3dce09db04b38241c12f637851abc9442cfb066d8b35428330c9e967d8b0f928587b81c34d7732c995bfc6f0a083110d2823442e7a1f3d05ee9a7fbeec30c9d259d6dd8726c26b4f69c065d863e4a0ca50f3769d86103abb61060ebcd8410fdbb61b6bd8213bb6c30c1d79b0829fbd6c3081d35138307415eef361a4e390fe42bb65ab2c9b0f4e042bb60cbb0b3d82dec11f61e0706438291c128e0b47069382e9c10ce0ae704f385c5c2d2e66f57450823fc15fe0c370afba06843f1e9c6106308de1419b617db056d87f6c182e1d671ba0b7184fc261ec310f48286c3c360d1b0b8582a2c13161e4b0ae5878ac2e960a2b0b2d87a2c75a215b96830823bdc4c21fd5068a87c543fde1fc90f92820a57341e2618619855943dca) (ReplayFast.packedGroup 6 0xa761347963727a912e149055bb53242c7220e73c1a8dd9c2bb60cbb047d8781c190e0a4704a382e9c10ce09e70b8b96acdce12f8c9347987fd417ea7dff0ec7b8e45699256270400822f4633e8911321687a6c1336170b0445834ac2dd6092b0fb587fac163616ad7e6499a143e820b415164831f45e9216153c8868b263d461e0336629364bf993080133a98348412421e210ab689a5c7b520a5d2acd6d327d1421f0eea64c839c2bb617172d59b9c254192f8c990f48286c3c367dff0b8582a2ce0761d8ec464c2fec100e0adb05ed8599c3c2e6bb8d064c2004117a68f314109f7fc3b1e2f5d0b3a89f05c7220d0d0b9a87cd418fa1e8104c1b8d2465520c5b052d85c2c11161e9b05758326cde2e0ce30ab687e3418861f21061678d2610020c4918cfa2444c85a7a170f4d8266c1992170b0445820a42dd6089b0bcd8756c2d5a98310647ba5242e667911354182284ee21e9498619831cc2b460a5d307a821cc2c7a1d532c32785262c7220e73c1a8dd9c2bb60cbb047d8781c190e0a4704a382e9c10ce09e70b8b96acc938e7dff5e24859842ac2824910f48286c3c360d1b0b8582a2c13161e9b0b2d87a2c655222d13c44823db049368f375b08cbc378930801045ea5a24d1e60c1d75b0832fca15ae3914a288a0845eba27c14e44bd624c85a2dcf0f4d8266c3b36170b044585a2c1596089b0fb587fac163617ab46c485dbc1526f4891ba08308c2cce1567056d82f6c118e08a7060b87c9c2fa609ad0ec9aae2486aa0c7d06868310c3e6a6c90d5c4c20043d4617350686825d43d021d4124b3831d42cda086d23f8859c418ba1fc90ba68e9842aca327ac6c4c3295d311f589845e8202c181632a92bf98316c14b6170b044587a6c15d66f1725ca7a62610020c49045e990b4633e099b04458562ddd124355063e834343e6a1e812cf39e85c6b09ee89840085cd41a1a09750f4087a642d6250a6cb44c200418920cc310f48286c3c360d1b0b8582a2c13161e4b0f4d85d2c2cb61e8b1954bd225f91216310f18bad84ca41fc899d68ab224f1120cbece44fa284175dec8985b2949a359130c1d68309e22416ddf48985499cefc1065d48984008312412220d1104809b4ac2b860ac310f48839cf06a37670b0d8576c11160cbb047d8781c190e0a4704a382e9c10ce09e70b8b85f2c1656b7096784c7be43db21fe519d26dc27d1421e56eb84e40243f5d9709b6269b333ce1349c705c769c2618921fa504328319414ca0b57063b82b3c123e159f04a482d242a665d350b8fb542418c2bd09050683034d1e5bd09d50482a3c45a21e8b288c8262d94120d1b060ea8823aa130d2d0400aa824151e72f93eff90654113e77656504830742cea6e55066182b0c43d28a09050d8586c12360d1b0b858222c2d16098b053587aac2bd6085b0f7587a2c121a16ad0f9a87a0411e21f6d0ec98294c3fa61ec53f5987d64135daa098584bdd83941349c7054f628263e4a0ca50af7825bcef7e0a9304196882643d268f2e104ebfc43d5e165f061f85abc116e0a3f0eff85ffd481209050582859bc1822ade1045f69027bfe208bf6804878b4115a0bbf540487f843c9da809c404b2026f07621e8c404da3cc92160c1d26bb74026829a5ab2c804c58e51b21e009a9298332340130c491642856a4105208b1182c77fc6195a68b5115896acb5fe31eaf0b57bdfc31fe30ab11e427dfc715e20a3f061fb9fc32fe3f8f10ac779fc6116e090f0eff85ffc2cbe08bf069683415a7e21e4f3fed8330c43d259773cfb74fc61612def164f88330c2b8621e974f08286c3c36166f0b8582a2c3b561e9b0ba58eb44fcee5ab30aed8276c3ff6096730f98587c3e4a1fe50aaa87d94a4d1c9f1b479830749216777710b29542c5eba282105df88b44a15a4627389b77bc614aa095519548316c2cb6170b0545829ac19161e1b1168887a4d1e60c1d2485834b4af6e21652a8582efc8c4e6e56c578c27d418020cbd2b3d878d4126a43e9171470bc7f9e2098ec178c2e348f1dfcf1845ebe3c43b7a0bbd05978577c13fe1dff2ababd9c43a7dd4f18bd6925ab29e30c430b71885c41135c4f1840085a0511e1f8f18400bc3c42d0208190f67822bcaaea88f1fb608573be1e38f317d98a5dc43c5a5ab332c98a8a4769a27491d1a8576c2f761ffb05e3b5dc461d237d526a087f53aee30d2d379965dc776e20c57056b955d42c72ade104eb6edc618020cbd6eb88346416321f7d187487fec100e15db05ed87eec10920bb11f809f824112ab5d0eeb8ed9c5eae20a3f2aba90b4c2c72ade0fab8c3004197a0c336738824d43a6a084105af822b457ca7f7510b28a8a4f7963b4d13a49cf347e22ed9104398576c186208310add8269c18a208d1237c8ee545d920d08e738d55d485a6f6718b1ca4d836ce30b8d0682b19c42c72563b69e8719c618020cbd0f1a824d43a6a157705c0821053e620a3f6b18ad3443ebe16757a58bfec414aa1e9505caa244570e227c1321687a6c1336170b0445830ac125615b97c388fc042bb23b87045c7e1c7dc620c48dc38c330c3d8621e957188286c3c36170b05458572c3c560a2b0adca1ec417de17253cb17fec7fb620cc310f48286c3c36170b05458556c2e96165b1954aeec42aca1d556798a1ec67e0215d90f5c6eec618927b116168b2b443ee61da9163d8d5ec2e660cc90419831742b460ce50509859cbfb630c49061989f0575627b11616882fbd95a21f33044a876a411a22c7b1abd8c9ec546a1fd50664831742bb61dd10aa38751c2f761ffb054882b6c3db608490fc487c1c127608b1043885eb42ae216510ab785f4cfe060b650ec987bcc3cb26f7b3b1c990b46172159536c06eac62aca1d5567988fc042bb208b90f8caf2c46552642d0f4d8266c2e16088b0615824ad1961bcb1862d8796c2e16168b0f15858ad196315b974807d2c6100208bd0ae18a0845ebae391136c834342e6a1f35063e87a042eb2b0b12785854e46ed232a8d858c2954114a642d0ab787a6c7146170b0ec98b97b7e63)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9958dcacc7f84fd9608b8ccacc30cd74b2170f4f2c8330d82b29219041985c4c10e66fbb068b7056618661f3305ee8554ddcb21fd2cf2cd75acd1e5ee59860b8585c122e0adb0aed87f6c2d4e53db1183821ec3be20bed0ed69e57374b30b090656830cc3b9ed3990f9982f742aa6b219045685f3dc722282117ae942b445a287995a2c87d3d2f321f25582c82b6c152675c4da2cc558db8d2171505c385e1c3f0e0adb0f6d8576c2a8e17a7058b823ec13ce1597207b8b5eb60b315630b62a5e6415b60bfb06838211c2a8e17a70473874f43f46155d5d8c8225411721fd50ae88a67b2f331ebb0f8385b1c2d4eff68c3ccc31ec14f60adb0f6d85e9c182e1ec70f53874f42fa615ad3d0374e6618668a190fa787c95a2328b190ec9bc26410e60c7304ae85c4c10660cc3045685f3dc722282117ae942b445a2a999063d82b6c118e08a7063abba635333ca990aa787f950d32ee99059a831d41a1a0ac70f3a9399c2bb61ea32b5a9161cc9e5ee99843699fe419da08b12b5ab31442bb608290b5d8761c77ca0970c34cc329c154e1edb0aed87e9cad6af589327972a662ac6bc99724c8229c194e0adb0f6d87c1c2dce17fb0b31a1c6379330b35063a83434158e1e7527338576c3d467e0922c3820a4750de499843699fe419da16ed0f76822c4ad6acc510aed820a4134e7bf90fe47c2661a2e0b17044b82b6c3db61fdb05fd85e9c110e1ee704bdabc6419860cb8d78cc558c115a17cf0b31b8e4450422f5d285688b457632871984028274461d1bb198aa7bd6242dc61d9b0b4585eacaf658b1986198558c3fa617d3066182a4c2e260b4f04398345c162e0897045682b6c3db61fdb0be782fec2f4e08870f73825edc722282117ae942b42cc622d1045c82744b81a154f0eb287f95eb122984e88cc30cc2ac60c17050b8585c15b61edb0aed831ec3e0e16470b738345c160e0ce7054b82d1cad6a087320fa85f742cc61d730fea82a54115a0805063187b4416f18a198fa9a886564330cc30fe9a48663c2e57d1065c68866186608ad0be78a084a15a94511168b5fa4169e0ca5680c85f4c2e260873068b82c5c15b61edb0abd82fec2f0e09250b12822e42ae21d551e04855742ba25346e80cc30cc182e0a170b0b82b6c3db615db05c38345c198e0ca72b5a8249410e60c75057691fc3afd30a9338c885f4c182e0a170b0b82b6c3db615db068b875ec198e0ca7054b9691be7d35ab30aed85aec2b761d870fc382b1c138e0aa704d38585c55c20b095e348773d33d247330f928329419861f4f05a79a3cc183a082f054987d4cbc5599e98619955cc8e660c6106619a3cc183a082f47b4a23a5e72208730f9e85c4c2f4e1fa72f1582b6c3db61f53063d87c1c2c8e16e7054b87d3cdb160d2d4a28bf3a411f2ea690ffc87c5468fa1f450fe485a8c169e08290eb29c56412aa32a96e28ad5a3f9d30c490aa7a5da43fca39210ed48eb4419922fe90fb28a614101632a9062d8296c3cb6170b044585a2c3d360aeb060d82dad4ed188e9861987ccc17badc690aa985cf42f4e0adb0f83bfda62dce15630b7a87fb42c1216690f34883eb1ed30d1726bd82b6c2aba22a4cbb4c7f24152a7dc8d3b4c31242dea0d2d067185a8d56d20bdd0aa9a99a356d308bd0619bce4410e61f3d0b8985e9c3f4e0adb0f6d831ec152e38a50fe482e8c13461da90ac6831f43bba3f36dab4ff1a43e9ee1693206879743e7a16f50bd387e9dacd20adb0f6d85b9c1a2e1d7b36c5ba9a4100a16d15004785a62f9e0c75059685bd5acd2f3910f9e85e9c15b61f070b738345cdb16ca690ffc759a61892326505eea99a62fa61fed0549855c42c120b4f47f882a23d4d30c33122a821cb94d30c330eaa8225410e6171333fc87d14116209710414b3143f8d31f5339966f1a62c464732ee34c754c2e2a1624f634f18a5e7521e2d2f16631a618920ba3057187a6c13361d9b0b858222c2d161d4b0565831ac19d60c5b05ad8332c1256086b0fb58756c2f56b7a90b4a823943eca1733066485774a6221d510534858b43ae21771047a6dea610020c49045e85554142a16153cf9833242e6617fd04c8829745a021f293bf985d33e7535d3504eb85ddc3a7ebda9058487f85f68208f94bf86f6a62b1e163976d4676a73b224a72f6d4d78b4fbfe49c70b1f878fd855250ad3d4989f04f06a419510738dd9c2bb609e70b8b8565cac4e0c493ec9990b43b521e9b04cd8766c1992170b044585a2c18560c5b04958756c2f567253065e830cc2ac608f92bd985fbc162a1fd50ab2855542c2a173306398568c10e679f30ea987f74142617d30bf98a68414fa1e62e154c330ce5f2783520ca8839c6ecef4890aed875bc197608fb0f038321c128e0ba704f385c5c194a88c90f5c826e43cb295290ed7ad4a42fde0cf10ff2a2ca4fb261da95394b7ca4f1121e9b1f389551bbe530c49064482e8c15c61e9b0ecd85c2c2d161d4b0bd59f3cc1991a729845e82e8c15c699290f4d85ff42e1667470b558560c7f498b29840087e5465526f7b062d8296c2cb608530b858222c15166747045582cac19167cbb0afc85ac47c81b52986008bc2dbc519529860097acc3bb249f50aa094f6c178208d12802664a615c61e9b04cd8566c3b36170b044582a2c2d161d4b062d8756c129617ab1d68ad8a3bc530c3376408a6843faa1fd30419855cc66d1b6298f92833c494e61e890ab2966cb8c5309f50696be0a3f4530c434a78966b419359a29b9df93efbd45308f95bb06a8a61866378506708336c2db609db0bed9704c15b61edb0aed87f6c17f61547060b827ec3c8e17170eb387f4c106655830fea857cc152a087304b98d9ebf0530c49045eaa824832a8dc9069182c8c2e46163705fb858cc109ecdc906618839dae12a7617a448576c19de17170652a23243d721e596de488b44101a0b0b3eff85c2c3d7e176b0bf5b9c43b793e3c916f487a6c2b36170b054582c2c3a96094b1d689a013c7931d9504aa85be41a560b2b0b858222c3c961f0b05a59a0139b93) (ReplayFast.packedGroup 6 0x17530ea98305c3ace15fd1423821cba30b5d350b9faba142b7e08ad3e099f704b5ea15db4f42c7fec2c2e737ad742c2cb42c7208017514831bdf6820a4f6db09a3cc1986655955149271c41ce3e171bb39ea4414fe15db0b3a832ec11f61e070b838321c148e094705d38219c13ce171705dcba21475a21d4b05a585d2c2e16088b0545829ac2bd60c8b0fb688b4411e22aa904867a217fe0a080d7a44a23242dde09b90f5c832956a520c1f0ff2833c4dfc5ff058624b4c1445a21f0b06458222c151615eb0ba582db43eda0add0f6e833c43a7a0cc9060f820a5bc52ec817a448257511921fd505f28af1485c9d3058486829ac3cd6096b0b8582a2c2d160b0b0ea5827ac2b36154b0fb698be43b120a553c4475416100208bd5082af814106a0c35051a858d419ae097704e78787c3dbe0d052e9a9f7fc12be1d5f05969ddd3420b0819046787b3cba6ac4f0df02c34159c09de05862bbd9c43cadee05860ea5c235c0b5b7b11c27381618020cbd5384a67643c6a09350e9a827f415ae15770aef82e041082097d0bbeb88143c5a5ab30aed82f1c1a5a540d0aaf788174c7268f37b7c82c25180a0b5f045696acd7df215db3a068557b180b0b8d13e08a08475a2aef9060e88b443ebe2f5d4a28b8e457df2eff90ad7befe5e00abbf905f77c0162ac61f534cfc8576c2e7609e70acb82b443cc60b150ab485fccad69eff9e3fc82fbc3ea699f90aed859ec11f60b47043385c5c81edc7f98b6287c9561a1fbf9e9fcaefe642821f250f4d8766c2e16168b062d85eac655257b2e9fcc312417de1f534cfc8576c2cf608fb043385c5cdcee1fc97ac494f6c1052155d1b7c89b4415ba0cc9160587a6c142a1d51063985c2ce20d99f985538269c2c2e17ed237c85f4c2ae20c0934ff82a4c18da156f0458832941511bef9ad598576c154e09a743c86bbe62abe43e906089bea3edf3098f4f98b32e525720b8d13e08a0843fc2b1394d7c856bbb5f38cf9040066be65ebae39144bcb7de43fca21410f4d8266c2b36170b044582a2c2d56089b062d832ac16360beb1954aa3e569f18cf984babc3e43d01b4f9850e8e28c2cea73910ab7a60c41a1a29050b9285d94a3fe0a736edc6a3e6143ab0f90b9a8f1cbe1f31e910ba66c3e671460a1d0ab79ce4410a63c7314828e3143d465682efbcc200418920bef5f9887d7c2cea38a30ab79589c4da2319f0f4d8266c2e16088b069585cac2dd60cab0fb5883142d5ad5790ab6858b4105a1d510aa8833243d020b650f9a87ac42d220d0d0fa08211418aa6d8106268dfc3aaf308014d3cb69e41a1a29057e648568c2eca1e8126c985d043e820a730f22625e63b2609d3693cafcc43ebe16754d3c83434ac4e080113688c67c3d36099b0b858222c1a5616eb049587dac2d5afcc90f4082d043e82da7916808a413b4f31615148b669e6100208bd0b9a87cd418fa1e81066cbe8a3a4f30bef0ff2a09e42aa68bd90619609e610020c49061987d7c2cead6316568876a46f720cc9755c83435cd721f730f99afee42bb617bb0553821243f12086d0458821c42ae20c5d0ab782d942e4addb904aa9bded8ab21f5911ce6fee61002153b065d8291c89de60f50ab28317563720adb0f7d828e5cb721dd10b3487e2417761edb0653859b4116208710ab785c95bb7209551954b156414b60b41044587a043d566c72eedcc2004ec7226d114829b1cc133615a30f408222c3ed64d92f2dcc2a442ca21d79045c85fec3db60ca70b36822c58ab2095513688f2fc5209b1b98edd82fec10921f890458821c42ae216690ab782f943ba217250548875e58ab208b904aa87964ec721dc4f35cc30cc3da60be70bf382b6c3db608a7058b99fc3d5730801045e85cd43e6a0c7d0f4082b65f45192b985af822b4f82673cd0aed8a5442f761fe1589c87e24ab1a0830e65cf52e416be08ad0ff0a38e3a97327c1061987f851c72e391589caece590a2bf314c9c87f4c10668f39051c87ae417f61ffb040382b6c2bb60bdb05f38345c10ce1fbb043987e2412e6678f0e9e63ce63df615fb0efd82b6c2bb60bdb0edd8205c3f12678f25136ece618661f5f0b3ab58c50fb21f33619c87f4c2c2e99390aed8c18c2c7a60f4e19cc31243b261d5305f7b2b443b520cc94c9c820cdaa7208076a789bd3baa7308bd04dc87ae43e321e597d14831f43d461735689c664e6182e1e17056d82f6c3df6080719fb6c4e611f2c2f0e89cc312414260a930f01855bc2e36172505b28fa1c151616290494823ac2e998e39ad598b964f79615db041985bed6f21a6398661b50e4b5662e590aed85bec178e0aa704d38585c111a08330aaf887a414361e1b068d85c2c1516098b0f2585d2c3d160a930ab7ade450f2222d11d68b4183a87308ad21f482d7c15861ec310f48286c2c361e1b048d8346c2e16088b054585a2c13161e4b0ed5829ac3d360b9b0aad85b2c15d615eb042d85d2c2cb61eeb0f458caa567b2098f0ff0aaf650fb21f73380c61f661866a45123f8821cc1a2e44db058b6af661866c85145ecd57fd31a267f0d9ecc30cc45a23ad152ec87d7d90a2a45123f8821cc1a2e0adb060b87f4c10661f53050982a4c17de156f4bb0a76a34bb31675060e8e354121a16dd160182b8b33b30c01065e830cc2ac6ec69048c8346416321719062b826dc165e1d810fc0855f43efaf3e90f16be564105ec4d90661832e417f617fb0ffd8201c92d60adb0f6d8576c17b61e5d04ae855743d760c7b0bbd82e1c1a2e0b0706238339c3f761e17043987f243f4608336e348c9ec152617ad05f285de42ba21ed1042482424cbb5c4d9b479822b4195a17cf0ee7b8e444f8228210b3a830742e1e0c49061987f8572b230e905fd85fec3ff60807056d87b6c2bb60bdb063d82c9c1a2e0cc70653832ec3f7609ad063a82125ac6247f1045887f24c1ea3f010439876a42cd2327b062e87d3c3ee60cc90ee8855941522c55904aaa2444c85a29050f4d8266c2b46170b04458226c3ed698310ba671566f20e6d8112e07e56612da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff051f82ffd7bc992158ff4b88563ffe0a3f05ff822fc3e3a9de4de0ac22fc3fd2b41519548596c15161e1b10f49ec0b682b4ae310f4832141436161b0f0d8346c2e16088b05458262c3c961e9b057585d2c3ad6165b0f45a0055c02b0b2d3c446805675a222d159f260056177e673b0456834b50fca0c610ff08de143c9e09db1d688576da0c2171704f78a00597c987e5a04e8a005a7ca3ad11168b418413decbe58f52983fc2c3eb3e58f92a7e43a7cb1e4f068e879fd47cb16750571820b43b462034def2c7fa5dbca9de5860896fcbdbcb08bf5172b259583ca163906428de143fc209db0f278576c2e2e7c13140082efd84120b2d05929bfcc3d4a09ef37df9a3cc4f8250ad060ea951383cb16390642834b579ca2b810aed8276c147617bb0ffd8271c134e0967797282c9418aae7f1140093e34813a1e4f05df87c9501ca161f0661987cbe5cb92e505dfa2445fac992e5a04e8a0049bd9a2e58f0282414160a8d910b376f39792ca08ad05dfa2445faca0b25062a858e4190ae7f114008345c162e17170f8b82b6c3db615db05ed820ec17f61ec70f538276c12ce80e50661826e4c3e67f41112660396100208bd17ae8a084633ee3914a289a3cc2dc64cff0f4d8266c3c9e170b044588b44183a490b0f92822243b160c2b044d87e6c2b16092b245b8794c18fa173539bb83434d2ce2f28feb2c58e4190a6fbf13e09a3cc2dc676cb0ecdb9fc42d1622b537f987a942f563ad1060e95ecd112209eeecb2c300514ca0cbcf4b2c300534ca0cbce4b2c3004197a1ff304058caa418b60a5b0b2d85c2c11160a8b053587a6c15d60c1b06458786dc0ca0bff0fff828fd88ca1fe969328330c43d208bf0642832b534cb0c1115c08576c13b68a658ffd82f1c12ce67d2e932da3cd58ca08bf0642b0824456a0c1d248588b453a8a7eff05df6b196195a0c8506088ae042bb609db05e39efdc4282600ae232c78b43fd20c855432ba194d7ee7772f432c34b4117da8658696822fc5e6615db04ed82f1cf7ee7772f032c32f59b4a08fd067e876943fd20c854bd282cfc43d2eba5062787f84696a1e2d550465e9618021623065683044730215db04ed87fec178e5fcaf5d2c27d445a27b03060e831fd3b4aa3a504df82cb53a89a3a5aefa879742bb61f3d04ed8de1486d99da58f16822b53a8a09bee6d2c32f41866cea50b7e85f8c3fc61fe97f528593c3b4a0c8519759b0b4182e1f3f056d887a445a20cdb3f098de14183a442b2095878b53a8a1dbeff52c2e9465d60c17056d8336ca9b267bae752c7695b5498ea58b2b876dc2d9e0a2f0f1785cbc155e1eaf4352c342c3b4a089d6d52c7fa51b899aa59f4c88043d54b1fe9064291b75aa098aa58600874c416626df90b5b64a961a0aaca50fab859dc119e1e1f0fcf87fa43b4a0c8553846b2961002c4f15252822042c221d970e9bbc51413ada4a58400822f56f8a0b25052a82e55414a0c35051a858d42dae09770ebb87b7c17be1fe9332368297ff8aa9450600a5894112209370aeb87fa4115a0bd7448883214a00a0c610ff087e5c194a1f250eab9befc100208bd3f09b8e4450422f5d3216830743d36099b0beb85c2c11161f5321fc91f1c1a561f6b0bcd8756c2fa615db060b8321c13ce1717056d9eccc2cce0b6704ab8dd05424a0c7d21aa8344c1a1a67770f9aa69e42e661e810fc1855447a01a125865e830cc2ac61dfd0f5185cd42bfa0d0d0fec829d5b5f208c3062ebe48412c59625845ea48941a4617230ffb85af4137a2de90ff487a6c13369d850b858222c4e32092b2f91648963fd249c75812b4094194a1f250600822b5628a0c850e9882cc42e6216f7067b85edc10ee0c1d22be9fcb42bb60cc305a385c5c1066e825b5be8285c91fa1edb0ac39e4b3604b1f7770a2740961802b1450642874c416626afd0b5b7ff16117a15e30ef182f8c2e6e0c0f0b0787fa4190ad184dbe2f1f142e6e160f0ff487695c289c7c58400822f5c78a0c35051a858d42dae09770ebb87b7c3fd208ad69e2c757c3b4a7774f1e2ff714126e1ff778a2874fbfb8b163954a287fa5eb8a1f770aeb876951b8b0c856a827d71618028f450448822b4190a1da505eb9401418c21fe10fcbb202495c6e39128568bd744f820c1d0beb90fe42bb60c870b8b85a5dad8a080b6f62ccaa418b60a5b0b858222c3d360aeb060da7513ad8b0c494488990b4633e1e9b04cd8766c2e16088b0b4582b2c18560d2b0b9587e6c16b60ccb049587dac3fd61d5b0bd5ad314af668045066482e8de98a173306729a1cbe98b50731ed86d31618920c330adc8255cb7fa1d5752a282a15de8a17e50eaa822542aaa08732b5a831cc68fa0add0b998a21c619a16a31f99981c42e6a0cc9069485d33de8b17f90f2c9494c70898f458600ac5143a620b310456832143b4a0cf7357e9271ca00a16b70b7b83184183a534d10f48286c3c360d1b23c485c2c1516098b04748792c2e961e8b4b8467516189208bd067187a8c18fa1e75378b834343bba1f8d303a695171222642d44488766c3fca702b0b4582d944509a945851882e5c2eeef1458ff4ac5163b4a0c8563146451698220cdaf0a2c32153b09a14585b88f25b828bbf852856824b4c85a319f14108ba143d36099b0ecd85c2c1116168b069587e6c18b60b5b0ead85eac190a1da5652285f54f5226082e522c30cc2c46b785622287fbcaf6617af379d8576c2e2e66f51f0b97acc10661fd305098764c94e615652968940b43f92089504148943b888b16c540c09a1fc2bb60cbb0b8b99bd54b0a4e730bd7a0114638208290fe482c543faa15653fcf601163aa20a1520456fe162d7e1f2d2fa767e163b7617bb056d8576c1a2e0b472e416de1612f67a910fed8225ccde9a785c0c0ace142bb608490fc4832ec2cf617171279857c4cdea268b1f4b6ce163b761fbb056d82f6c19b6166704039974cc3e5bd858a9f943bc3dfd9d85845eb0825aa0a17bd0fde8578c3bc60be30e9b8303da309a585865e830cc19b617db1e5982b6c3fb6) (ReplayFast.packedGroup 6 0x97f0ebf85dfc3efef2753f09a2ad3e4eb7b030aaf82cfc127e1dcf513aeb45584eb081d6e3a8567cf606171eee3ac3415d8e99c75bf0985ddbd8eb7e130bbb8557c3e3e1dcf0e9f8275cdd5a2ba95e0a691d63cbebc14e23ac3004148216410b0885c443e221dc905cb87d5c146e09370b9b87cddff6a081d403a827d4f60580758f8e8575bff6b0d0567da878b41a5a15d70608a7d539f6b97b55bda82f5bef6be4b50aeb6ded6196e08ad606a65ed6504281b504fa97554196e0d0b0ff4b66d445a20c1d0beb830cd81aa1da523e390fe5254a15db71c88bd7414261713054985c5c10e615570fb982f743a7a0c5d6f62990b51222099b0b998222c2b4617650ead859cbb36b1f9705d29e5abd36b1fe128026a6d61866e61544daf64551ea9f1b58f6b82ddc163e0cdf041fb6454147dc1b58f8eb5453036baeb50ae48203dbd6b1f774f5aefcd4133a0d0ed75ac30cd896afab50bd987ecc2a6e0b3f04ce87fa589aa0c856d9a7ead7d56a0bc90aeb82675c969eab5f95a85dfc127e8ab584cea8c53e56ba2b56a6aa3455b9aa0c110f9f68ad6103a099d0f8fb72d3f96b178f0acea8c53b96b1fe96f9a672d7a9aab4b5062785fa41022c4d5526a6d2d71a2a84d504088593bc96b1f37525ac304511a9c4b5865b87dfc3cbe9214dc5ac26757e69d8b584ceb22d4179215375f9a722d7a9aaf4d564b27c2d618220a9d766a742d63fc20c8518a38dd9d6f0a69232e7787f537e6b0c11426a77cd6fc26089d710a7bcd6197a0c33796abff5411fa08a3055185ecc3f66167d0ebea6cd4167ef2156d9ac342d2f499b3584fa975551eaa0d0b729aa00d4183a0ca50f92831fc15de081f616a82a4c3ea6b835050b855742ce216e50f6d875ec198e0ca71db48865bca6b0c49401a8eb4445a20c1d063f990b4ec72319f254387a6c13361d9b0b858222c2d160c2b069585cac3f360b5b0495832ac2f56cc350adc821bd446a081f52a282bbc150a0a935d1a85f4c3b26a14570046e8d6182e0a170b0b82b6c3db615db05438561cc1e209850b3885b941189a2358fa9834542bb21ff90f838321c15b615db060bab813986b0c492bd98207d008a1f530664820a5706a0a130549a655415ddb8358600988ac2fa61fc9060b830242fba0adb0bbd85b1c2d4e72770ff6826042de98035d5048313bffab9fd55feac7dfc1a166904cfeac32f4186615636e6a827d4baaaead547aa8342d33b217e30ff18304c16fa16b3197599eec182e0a170b0b8785c2c9e0adb0f6d8576c17b63ad111688307419b60c7b050382e1c2dce158706538201c2cfe642d18cf8598c3d361d9b0b8585a2c1a561f9b05ad85ead6daa610b7f6a829bdf8d20a1f52a287bbc56d61db93078859c48f95fed5862495ecc143e80450664820a43f920b150604878936dab0c010f4a832943e4a1eef050fbf1a414de6bb3045c97d2c1249ead58619859943cca0a5f229d7cb5619fe16ff04cf825fd7b0a09f5766a70b56194a1f2505779edec103ddcd5d18aa13543e7decd5867f85bfc12fe88d50a9f7d3563afe177f518a75356133e179f052fa8c5349ab0c853e9a713563b4a9214c26ac30cd11aa0bb30f9b8783c2dfe0cad0ff4910ab11ab8255406a85e943eae16770f4fb78553bc9c0d58ed2a645301ab9f550b9b8583d5c2a0afecfaaedd54126e1ff7648a823fb1eab0cb70487bc8536eab0c850682a1d532eab0c33043385c5cf3a62010c3aac3005e6aa17110f88aad55d6ab1da5065b6ad562fa20cbb0aeda5953e6abaa555caa857dc3bee162f04cf82b7dd4aa15db0b3d85c5c9e9e1eff337ab8c542c4631471f0ba95543f1e092d4dca69556837608490fc4912ec9975b955d18a82725d2a9995585b28ec93d2ab1fe906878342c3b4a0cbd3afa8f3642bb608670b8b880442e7a1623196487a34131a2e59060b87ae413720adb0fa187a0cb8599655865e87fec178e096732e987a34131a1eb90ada9574bd4ab09db512a6a9563b2e1757061ba0bc5bc2a7f8d36958330dd2c9a25585e38259d062982558f16b7154195a1df6ee2afb154195a1efef62af3154195a0a36e62afd154195a099efa2ac32b411fe0aff061b857dc2c5e1e9f056f876943e5a16bf0682b6e543f1e0be90642ade154f0acf95046a85b553f0a44ef042487e242bb6df9584ed857ec3ff60967285d73e5618023e1718a38839c10921f890aed87ec41976154104f8aee57a5421fc8edcac2c25372b0c33738a8588c190ab7853041b26554b2a66f510738576c1976ed950f92832943fde9a2904777b6561866b7152816ac65411de73bf041987f4c3e262a0ed2cac5c5c3e2e576f0aed82f6c12ce3e053fa0ac65411ddc99584aa8eb44c9121d4ad8cafe2543fe61d950fca8caa46ece3e1710738316c14b6165b0f2d8576c2e16088b054585a2c19761e2b054d87a6c16561eab0645858ad6e2a502d494a92fdc2e2a0b150fe49cba42e260832c94ac7fbc42821d630400822f5892a1e810fb8b92542f5e2d55044a87c542d321fc925b49caecce8de4958aa887d642bf1c4958f4882a642cf1f895e04a99bd41a2e17170f8b82b6c2bb60bdb05fd8276c12ced3813097a31a42f5dc09590738576c1976b715281685f943aca15550bd585a2c3b367888db8ac55943aaa65bf2a2f79c56154aeb153534b05130e2b0ae30ad185ccc2c2aec890aaa7ac5665520c5b0b2d85c2c15161e9b0f0d8f0644281e315b62785afb462bad15488a824fb062b65d36cb2826343daa44b305da902835a2b8d15748a87c7b1a2bb5150685a48536a2bcea5490a7545618020cbd0f1a824d4163e0cdf0b6f87fa4b265d9158685b3a93322b0d0b75527a457222af115448a72456173eb614c48ae5854acf5f11584ea876943cbe9de4c88ac30cc173a179d0ff4832b50c2a8e150a9e7785613aa1dd52359b58535c2b0c5f05bfad8531c2b17a717f19974b6c2b1fe94ef2758562faa7b8ccb0ac30cdcc2b16650f3287fa48a7586158608832b4190a568f0bd38219c15b615db066db6593e42b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf62d865e85e9c10ce0adb0aed8599c2c2e718f3f997e8b61002aa2d0b4087b3dd45bd0f5697a6a8b6117aac2d0bde8578c3bc60be30e9b8303c18be1fdf0bff8342c3b4a1fe9064282275a309ac2d840083125bf9a08810488834442eae0ad70b1b82405999aa82d04eb822dc133a0cad606a6a0b613ea0ac310f48570c116e161b0445876942f960b2b0ff4832159e12de04efe6ebf34173eefcdc352877fb5f9b0c334ae6859943cca0a77068f82c7d999a0cc346e6b373443d21e5f050d8786c1a361da5068585c2c1516098b0f2585d2c3d163ad1116887fa4c2760c85040e87f5567ca687f0ef7737374cea1f1ec6e6c5a3c2fd21e5f068591bb32b9ba1cd04fab8735599acccd10f48786c1516165b1954a27350d4a0a3ec4e6e1a951eaa1fe9040ead053239bd6cd0619787370d4a090ed0e6f7b342eee090f0685826759d49decdd7668557d7eea0a3ed766f19d412bead15040e8227548e9d6cd8b8a821cc3e26f2cd06708de1419b60adb05fd8305c17a61fc50ba99d48c1971f2cd865e9cefc17a61fc50ba985f14104a1eb905fd82b6c170e166715a491373599b86a5061f73337e99ae4ccc666c797de429f4cd86008310417920a57433a793361802d58d0ff98202c14aa095519548316c14b6165b0f2d8256c2e16088b054585a2c13161e4b053587a6c15d60c1b06458786c16d61f4b7ea682504139215c90adb877dc101e1e0f068787fa5d69a081d04ce9f84d5ce9eb4de5a6a92d43eedcb4d84fa9f84c190a1da54552830742dee43f90aed9271d2ea9fd4dd7c6827d5ed827e13040ebd9343fd2a54d6ca68243c116e1e5f0fbfbc8534a9b0c330bd987ecc3c6e17f764b276537d29a41ad36957a5361866d14d50a6876cc17660a0f64b2745362aee0b1f066fb8193429bfe4d053b87bdd5289fe4d8619ab935c0ca0b9d0bceadc335c9b0c330b3287994c275f64d867f85bfc186e15f704cf85b7c12fe1eff5e2687d5415aa09d50eea9820c17d26183063d859ec3f1e0adb0aed83074182e0967265c87efb789bec4d0fc782e95a169ec4d860e88b443f7e1da50624830cc190a0d2d21fc9589c2bb616bf0b3d82dec2e2e16973c3d8de1419c616a377c6875553f1a0873193d85c543f921fef04148214411babb10cfc6c5c4cf49def8daaf79ebb35f1bb78d0b6f854fde16a1efedbc6c7fa58f1a1ecf0617834bda5e9c78dc5c685d5c15ae1fd70f1b82cdc116e09d704ce9c02b171b0cbd51c6833f42fee0b3f6c5a82ffb471bdd8d7ec687c755ce9fd8de45a820fddce9dd8d853b855dc3dee0a0f048785ddc133a0cad213d756361002b18d0640828c414ee15770f7b857dc2fee0a0f64c6b92342eedc98d84fa9f84de5ea090ed8c6c3005251a09410e9882cc43e6209c90ae4856dc3bee080f0f0787fa5bd6a09f53d818343c103a0d0b434685adc174ad024c346c30742dee9a8d0ed29271b351b0cbd4baa8576c154e09a704b38585c3b4a777ac946c32f41866d08d047e833f411460aa30bd987ecc3c6e0d2f0b3e875f419fe1fe9524682cfdc91b0cad75866923613ea7b0305ff820743b4a0c857586878b4115a09bf17ae89f0450429b34e846c30cddc1a0b9d0bce830bc19be097f0bbf87fa5361a09f53d8187dfc103a0d0b5b86c74f42f4e0867056d8576c19b616670ffd8585c3b4a737acd86f85d4127deb0dd986a8c343d6e0ccf0697aa833661b08010b8085d5c3c6eaa0cd186ef4342aee0b1f0eefaa8337a1beff5768685fdd5fe9ed0d8619bb8353eea1fb3067f82ffc3fd20d0b4f06832143b4ade0d060e831fd474a09bf05968bd744f822821779a8de1419b609db056d8576c2f4e167b0f9e8e8a42e79de0daf768313b3c1bb975059f7b8370feaaff54752830cd541a16650f328333c1a3e0b1f04cf8297c3cbe9f750ff48342c103a7aecd506fc8342dfe0c3776fa7c8363fd2c20d041a87b3c107ee7f5051f70837e81a08af0bef87ffd3eea0d0b040e910ad981b1da56dba8de13e81b08016c0687c04110208b73695a7dd41a16081d213d906b3b01b08bd7006821f4187e0d0b6752820743b3a099d34d687a3bc01bfff56278b09d5b22af214fffac27d53feae8f50b5767fd7dceaeff5840ea7dd35feb0801064082a0414ee15f705078243dcfeb9f750685820759d4987f58400878b4da56f3f50640826dc14ee15f70656b6bd3e7eb8ea55efa8333c1a3e0b1f04cf8297d3eea081d54da6f7d73bea1fe96afa677d62dfeedf58b1782b7c2dbebd854fba827d561e9d5f58400822f4195a08ad6278bc7d53eea0835061a828d42c6a17df061f8342da789f1f5840eb87d42fbed915061f787d7e42a0d0b78dab3bd575ea0cbd061985f8c3fc6fea50b2773bd775ea1f3f0edf83074504227c10642876953faa7e4d48a28de1375ebb145468a76bd610020a810abb8283c121e9c75797ac342c103aa944e97ae59d42b9d92f58619bf3d4186615b3667a85bfbf9ebecf50bd9833fc2b3a9cb4f67ae23d42d3a84d4e67ae53d42b3af8f5527aa63d509a994f58bc78263dcce9a4f585e487e5c2b3a84d4fc7ac7b5c16ee083f547a663d62efe88f4f47ac27d57169a8f5ea8a85674131d88f584fbbf2d412fdb0f5840eafcd3a1eb09f57b60643d6197a0d0b04ceafdd42dfaad7519756fdd722ea8ab4efbac28442d6d9f75cdba827d576eaf7753d81877dbeeebd7753d81857dbaeeb8ea53d81833fc2dfe099f0b6f825fd7b09bb75bd81830dbb6eb9145197566dd6197a0c334752ab9d51aea16fd0bf187f8c2b661db30f0785bfc3ffe16230ed28342c133a0bd356bae13548d1e0c16c6bac3005f4eaa57504a0877dc101e9eb4d2bafe5d42dbe1ddf68ba7e5d782eab975861987ecc19fe0bff0685826743b4a1fe90642a5e93a2eb0a3f48bac2675aa29e17584bfa2ad43efdc175cf3a85b7c12fe1eff054eafcd33ceb1f1d773af54554629ae758a9f8557c167e093f0fbb87cfd44e996758608b99d63e3a84d4d33af06d58ceb1f1d568a619d62a6ec474fd3ac27dc19be) (ReplayFast.packedGroup 5 0xbd506858782c141616ff051b8267c2dbe0873068b85c5c3e2e0adb0aed82f6c17f609db04b3b57b413ea21e90ae18286c3c36170b0545ba8a43b56174b0bd78eb44aedeadaceaf6fb354a1ea153ef2f6c7bfc196e8ccce2f6c300519da1e2d50f6825043a620b310b9887b24139215c90efb87fdc101e1e0f4436687b779daf8ad7776824dd7ddb0b9f04ffbbf3411fdeeede6668330c2ec696ed0ee4828dc3e6ec0d4cb76e0bb42dfe099f0b6fa96b413ea21e90ae18283414361e1b068d85c2c1516098b0f25876ac2e961e8b1d68baeb305db892d0696ba2b379db0cbd0619833f42f6615370696a783319db0cbd0619a75b419fa09230bd987ecc2a6e080f067fa9535999a0cc368768eb442e960a8b0f0d887a53c19d0eddcba82cfc43d21ec3050d8586c3c360d1b0b858222c1516098b0f25876ac1736155b0b6585d2c2cb61e8b1168b6db4115a4a6904df76db63fd20c853e82820cc3fa60a135eb6bb81418fe1f53040f82a4d474a0aef4ed4826fb7adb0ca5054982bbb3adb0cbd0619be2b548da16fd0bf187f8c10260bb30f9b8783c13fe1e7d0b7f8cbad92cacccd060b8285c3c2e0cc3056d87b6c17b60cdb063d85a9c198e0ca704038bb055cda09f5345aa13535cdb0c010f9f887a415860a1b0b0d8786c12360d1b0b858222c1516168b04c5832146f0a1e4b053587a6c15d615eb042d85d2c3dd61e8b35de904ac137222d10edf9d5ad4bb2167f0436859b42aba163d0fe087f24adee0becd236c300520da09410e9882cc42e621ec904e4877dc3fee886de6668330d60dbe0ad5f9a87ddb20dbc5ad047f828dc133e16df66668330d4b5a09f510f48570c14361e1b068d85c2c1516098b0f25876ac2e96165b0f458eb44655222d175d6c3215d45217af66d6bb8143f7e7d59227d8576c182e1e170b8b82b6c17b6787b0b338201d5b5b3785275d736b6194a1f25047787fbcb826378539df972cb4b5bbf350a9f716b61802892d0b2085c443e221dc9049bb11d41986f7b504fa887a415860a1b0b0d8786c12360d1b606a85c2c11160a8b0b458262d254a08ad0f25876ac14d61e9b0575857ac10b6174b0b2d87bac3d161fe905eb8eb44655222d152ec85f5c8f8ea8ad41568329415261556c156c30ccfab244fb054985c4c2bb60c170aab85c5c2b2e0adb438a821cc2d8e095705ee8bcecd68df8ad841b827dc12fe177f44967a2b721ea1f3ed456c5a9c3d4e0adb0f6d8305c3cce0b17265c782b613ea0ac310f48343c1436161b0f0d8246c1a360d0b0ed285c2c11160a8b0b458262c3c960a6b0f4d82bac2bd6085b0ba58596c3dd61e8b1954ba4b445a23ad1044ea0cb43c5a1fe90642b34b3065b1fe90642b34b4938e08ad0b7ba976419edcd2ddc96832943e4a17b7043bbd8b48afa15db05a385c5dd04a9aa4dc96fb8142dee6f354baa7a4b62d6e17e90eceb4093125b0c337d1682e742f3a0cdf0fbf8342c3b4a089d471685e9c10ce0adb0aed8336c2cce9e84c716c7fa43a79))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xcff7e0e8313c2fd2b69d059f8204525e9b69d84fa88ad4190ade0d0f16834155411869dc94e827dc145e08df04bf82dfdf15afc1d0f0285e3c3fd215a55fea64a77453ae29d8657a3a93453b0c015c4e825043d9209c90ebb877dc2c1e1e0f7e0e85adc2fd2e49d0fbbb7dd509a9e49d868788ad41a16e92d0f02a2a93713bcb1d057f85bfc146e099f056f85b7df83a1f8f05f487bfc174a1fe10642ade156e3a08d50b6aa7e1489de08490fc48576c7bd6df94db8ec300441ce3e1718a38576c10921f89065db2c05772a166904f8a5284a009cb1d860087fa55a3a16410b8887c442e6e1f37768e82c24196e0c85115a8342dd369ed1de50e87e5b5a3b951d041a82c7c2bbe1fdf041fa26d32a3ba51d728ec5f7ddc39a51d8619aa4742cca1e6505cf8317c14be613b46666a477e23aee1d04f1bb073e23b0cbd0619bb87413c617e30ff1827fd1eaa0d0b660699eed943a164ef70ec34151259ae1d8400822042c221d97062b85d5c15ae1fd7061b878dc166e892d0f02824143cae821d48048275b943bfc1d0b6b875dc139e08df056f8277c2fbe0d056fe66087613eabf34fe0ee90751d4aec1d0ed28343bd83beb550ed287dfc147e1eff720e85e7c14be9614f20ec77fd1ea9a41d8682a3a95903ae81d0491824dc3feebeecf40ef33341986881ce40ec75fdf159881d8600b7fb412821d31059885cc43d9209c90efb8203c3c1eb06ceff6f3fb419fe0bff0685b17b39fdb0c3372f6b17b43fe6) (ReplayFast.packedGroup 3 0x17af0482b3334198621e9050d8586c3c360d1b0b858222c1516098b0f2587a6c15d6174b0eb58596c3d1632a95c2e82fa4c1061f8f0b3da80542bb681810ff76e1761866d79d063087f846f0a1f8f066d8276c75a2a015683082b6c2bb61fef04778551c182e1717337aa47343faa1ee504398754c15260bd2ebcefb6743f7e171d0fc78eb45402a22d10ff7b41843ea68181343f823bc2bb673bf0b3d85c5ccdea0bd348e687f542dca0b450aa287f2418124afcf6cef8054ce760d2d51f263677ca3ad59d052fbb873ab3ba59d04fa822757339a59d8682a24b43e7e099d0fff6e6763ffea2e544966667619fe089d05ff6a676197a0c33570ea1a7411fa0cfd057e85ecc3f66153704078277c2bfe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b70afb85fdc141eee1cfaaef65742f4a1f570b3b85a7c3d3e1d9f0fcf8217d0d4a165eecaeea674103ae29d44ae98b74146d895de8ae877dc113a0d0ee8aee85743afe0d057c56685777cba16df0eef820fddc39be5dccceab97413c6ee1d057f6b9771b3a08ff0b7f830dc133e0adf0b1ca19742a7e0a9d0f7f6197613ea1eff0ed283215d452) (ReplayFast.packedGroup 0 0x80141ae85a04103208cf0f67830bc2c5e0d2f751660d761892f55d051887d24172e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 120, 123, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 96 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 123 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h96, h110, h113, h120, h123, h145, h155, h169, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b72 b77 b84 b96 b103 b106
