import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (.fork (leaf 17043571204103) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 64325524299797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117023) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 112713566560397) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 131405666967751) (leaf 113813078204559)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 119311441748119) (leaf 122610110881943))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767837)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 1941613) (.fork (leaf 62129722662957) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 112434676543674628493180980)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 66528440393833) (leaf 66528440295513))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4309263) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4210975)) (.fork (leaf 4260127) (leaf 4227365))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4325727) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4309357) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4555241)) (.fork (leaf 4588009) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4424193)) (.fork (leaf 4489729) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (leaf 1204315))) (.fork (.fork (leaf 1794195) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 14698250284) (leaf 11543666732))) (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc2a88564075b01de01e7e07a103f101fa01fac623a4298814c80a66053402c298989c50c05e2b3fb04ac4335385510ad007a103f183f5cc47485310299014cc0a68058502c183e3d0f7a87b26e3e0170c0b880fce43f2a11b0117c04764380a1c090e068de7037a837b80e726175471b81c54229b4fba0958e15442b203ad80eb8077803bd03cfc0f4207e203f181fa01fac0fd704bb988e90a6205320299814d00b0a058307c7a1ef50f64dc7c078f371e10ac604da1659171d5c2ce85dd06f3968550e7205c308a6862a9988d85510ac80eb603bc03cfc0f4207e203f181fa01fac61ea42ab016300b1a60e830aa215901d6c075c03bc01de81e7e07a103f101f8c0fd00fd607eb971e10b52620f03d92158c1e3c85e22e1d2170c1f9c844e02d10178c905ae0fb70570505031998620c2a88f1e42b0015880fb287d042f2985511f9ce1f142e181134c2a88f3f03f103f580b44482d42cd0d3690e5488be06f701ef50e06383a1b638f8fb0aa215901e7e07e203f403f58b51ae532c2a88f3f03f103f58c2bc5c78446f985510ac80eb603ae01de01e7e07a103f101f8c0fd00fd607eb986c0c3a407b2422718716e3ad85510ac80eb603bc03cfc0f4207e203f403f58c36e0f1e4226987110bbb70eac2a88564075b01d700ef0077a079f81e840fc407e303f403f580c66de3ec2a88564079f81f880fd00fd60319b325b0aa215901d6c0778079f81f880fd00fd602e183f39c2fa07b270d0210c8089a60f11e3d055d30c4185511e3c84da02f281005c2a8875c03bd01e840fc60fd702d10de64905a8728472b2379c0df00de60707953d56f20255a0bc4615442b203ad80ef00f3f03f101fa01fac06332f8460afb0aa21d700f4207e307eb03f5c089c05e3b8eb04014256219a9c2a88569056b01d700ef407a103f1837980e3a041644fb227d8256219a9191c0bef30aa215a00ad20672067335e7b0aa215901d6c0778079f81e840fc407e303f403f5b074410050c00e10d420a826d8137c0e9e03a801db41dbc07a003d181ea40f5407ac03d697f18bafc84d2026a816080b08170643c4a1a710d3c8d3e469fa1a080d0c0d0e0344035380d5a06b5037001a140d6606d9035601bc0c22c61284226dcc3af029846c1e5e853a3090218b03336611e0f4b1703188643a9b08e02e3dc1c41776a0145b5cb1ea310c03cca14e61cf4158c0ac4111e0797a1e71a804b85505fb09dbc3ccc10050958e08b42090227c08a60454022b012f81d2e0e9f075b83af80ecc076903b50207cbf8d83ea395a453611be60eb4219183c1089a044e03a6a1d4909aa055cbbdf076142e216ce859383263b7f360e82e3f216a70724134809aa05842f02db2bb057224f80abc05e22e19b3b88be1005c303b1b82d4c1b08633c15f0600433521d490a7404764380a1c090e068de7037a837b80e220731039c81d201cbe07150395016680b6485ba45bb2168c0bd80bde0308217f10cea8c3705f301449143e85c0455f81914282418b0c15e0752429d04535267411da2f8b76360e9a84da3049a18b0c11a85c3023aa1d8d0e0287024381a379c0dea0dee039881ce41cbe072a08a6982640bcd825e0c0085ae6d41060042d8a2dd90b47541e0ec685c8023aa1c0d1bdc072a72395a4e42eebb28b04421df40fe5780ec0f88f0e07ff1820811be5fc51fef05310299014cc0a68058502c1dc7db008181d50a6805852fe337908bf7c3fbac07a85c302e201714c09060623020181a8c0d287823033079483bce046b032a11e41dae84d5c0bf6044302fa1357021c3a580eca5fc40ec558ac4219181590f0807f003ca3812c0abc5def1edf605143be03c7d0fdc855ebf495fa93026b77bc1daf810ec09498320227604283db21dc2fe241db80f517f8e1f9e5fc40fcd5fc51dff5fc40f250fef2fe207f685e701e0cbf881feab8025e42300d8237cc05e876403c083f7c1fdc90fb43c9b64a80daadb4b1edd09577015212d40e9885e2b86709574334b62b1c046856502b301f822c5d70cd0bba526945df01788089c0f1f1cdfbb17820022ffd081a09b7026e013740e9c076c03b703cf81e9f6f5a127c5fff423c83a580edc077903be01e0cbf8c600442e21764877f56ce8b158dc3a42268178077f562b108645ff64298814c80a66053402c28160ede2c100117fedfe14206826dc09b804dd03a701db01e7c0f4f03d401020181c5fe32ca82134c09a80584bc3505c52fe287a6afeb21d740fc00fdf03f817f650b8a5fc50fdd5b3a2e1221780d1d4237cbc5c044d0226148f497b84c1f2431161f80f6adfa9031997f1d0b865fa40fed5b3a68b10585b97f0b8e2fd221610bf7a8f4f07ef81ff6fd4d64a87b757ee51e7c07e003f4dfa985ffb7ec50c12075d077b03f98b688055d0f675fac2fd4b71ddb258055d1e5d58ac42ae815790e7415740abc58ac6cbb08602d59d78ccb15884322f64a16a4089c044d022506629088c0de6437a21bd91bce06f506f701c041c2e0e1f071b01ca01cbc0743038701c480e3c0732038501c642e405f582fc081e4c0e980f1fbeab09574334a1788beea8bcf02f401d900f020f4f07ef81ff4b1603dba0800df702fa6a10281d9f7dbe0ebb7bda080089576fa6a114008a2045203a8b79180c6657262b27828590a1484e204f317cac0a2a07536c7981d5508d82c9d6f02052d879f01e390bc563f2be9a85dd12d2017880f100ed6111ea18ceef64100117fe86696f9c21820193e065003c281ee10f2a8cce431981ba51bae86ec4341034380d1006810354834dd2e2d7c70be320788111ea18ccae4c564f050b2142909c409e62f93a14e4117c21a62f2722b7d018c14541e2c84e50272179202c800f1743c6a29bc08d805790a5b0400440b95b25d97410010958defc079715b249f4804a44251a23fcbe105f06020721248092007b062c2376ccb8dc1a152e0f5b0212ae84ac42400120c12de8f5f4264025fd2d000bdf2d9d040045ffb77bd136e04dc026ed929820021f801fcc040903d9a3c7d0c6605e202cd177b40a2a07be6f652178c0b4421a76f6ca132011ae5db302fb01f690b82857404f3831fc0a148d4e4341565a825621801191c097f4b4002f7c50800b7743e8a18600ad80c7e457311df8591a263ebb601f22b6f25ec243f003f980fd885c402f0598aaf48214144350844c0222934dc1bcc86f4437b349a4983e4bdc2f1a948f4bc84598046f381bd41bdc4fa42b6493b889e54183043808385c0e1c070a02522128d2e4008ff048f97a6912ae84c8046b825bdbc7c2239bc7109574256225fd2d0004c005ef825bd131ede41056b8586af45a3b3c0ff087b8431a382ea60f92f70bc6a523d2f42921883dac12b10c662c9c2ec681e4509b404480222086491bcc86f4437b2379c0dea0dee038081c141c2e0e1f071b01c380e24071e038501c64bcbc85dd2ef6814541efeddb003e53517c1f6e85602ed98126812fe8489095157262b27828590a1489e62ef6814541efe84e50272059001f6ede4803e5261c00af289f60894198a4223037991bce0701716304f4027a9604829c829bc0ea6d8f30eab05c4b80504c8057705a01c16412b10980056e04bfa3dfd11af77ba0b0c85fc4573a5aa83d221712e3bc134c09a804d52f16a1e4dbb256de6bc5087e003f481e39bb2548f6bc348bff4334a327c0ca00ecf03c2842b50d3886820374962b10ccc8633439d09576c56210c8bc14844d022612f70983e096f434e21a081a9c2da82d9d2171017ed3576b802878803a603b581e3e0bf6a8050af72d010b1f03af03bdc0f4407e103f881fd0bbee84d502c281e41b50f71eab97e5c7a6d4421578b1588432022701ed10c6776360a726e22bb9212b2bb265de643f901e41089a04da688304ac6c56210c868b0844d022301128331485c303c921e501bcc86f4437b2379c0dea0dee03808385c1c3e0e36038701c480e3c070a038c85c80bb862782429c822f83710aca7446b971ec4bfc12b1145c05152ed803c5da8be078d6ed9825fd2d0004c005ef976a15080078c42b6386c82fb0235c09389b26593a8a6f023605a010bec0af7242d21271c57c255d2e565d9c04b7a1a710d3c86820343035380db2050a6ec88a1682562132015dc097f4b400161917be056c1420078c876ba1136c564100117fe84f4027ad784820021788ad68d6c92b931593c0d0c04a44251a1429142c8dde020e010a8ad76103a0802860044db026f8137e04e0027083a780ea0076d076f01e800f4607aa030683078b9c20f2f6e939730d0c66055d046f974ecbaa20789426d1757d0bca0f4e42e45d5d83cca14e6e94c12b10b34181d46f381c206e3e388e04bfa3cd9a8be079e42bd38599992a1788ad6885c327d215b249dc44f2a034303d390dc40dde2416b5aec8e9097c5162c014e414de04a343ccb73b879b4255d0864384703c4a1788ad68cfa42b6493b889e54572603430128d1bbc56bb103415b84715625be1e9c85c8a229055602c601634161e058a2e8f81e950c68e2e20b525d192d1d217744eca893eb51b05c307a7344510864384703c4b73f40f32c39e5c4ba130012ae863302f113e90afba56c9279515ad112de84a4434302bb81aae06b106ef01619b18ea2ea0c6605e22b9313e90ad924ee2279515ad10946868606ef15aec58b05cee02f1dce984abb62d871fc84ca2b70896f864703cd97086871d46f381ca00e7c0c6f434f5cc342d4973610b185b4c2d1d2170c321051141e9d04ac4c84014e8143c8713438aa379c1bdc0708038185c80b98e85c30477a3d3911ae373512ff5a3a42ee81788b9841e26b2ec1e9609b4044c21c58a1e8200a18010a6205320299814d00b065ca544df026fc09c00750076f01ea81e5e8f3643ccaf994b95007a542e216fe50ac70ea6089c0a1e42c6c39eae5023adc0fc007b16c95523dae4e23a7c1e5cd92cb8695c9743ae83af80f66db41b87304014256371f50824089f0229811501d2e076a03a921d590ea8dc802e3f2f259089c04da13d4168550b8604764380a4540c82c1634792c48620ec358ac42195bc585efa84083f6a1712d58d21883f2c1d381e7d65960958dc72425e58ac8256219a9b158897e02b2015a00ad20ad6075b01de01e7e07e203f4019c819cc5c4442e203f390fca853a2e2aa14c80a660f8f43deaf10c08d85b4a5e4b986c864702fbca7e45a7b439531d0c45c85a8346f711c889e548e4f03a5017880d000f1e426d0b1eae1d217800bc407e5478f214e809b4379908a68df399c556856d3b42c7c1d7c07a303f116cfee1241d3acb2c1001b8528816044f81d81b8588534b8575c2a2c9507518282b994ae10214140a685ab11cca23af81dec077c03f859a0ae0da3af81dec07f02cc007b3ae0b368551d2e0edf6c95077ead5897011b8248e97b4b7040044abb7015b4ac8479023d023d80f040786076b31c810aac56c9ae330edfb371076103bf59e082d4dbf9826a816140e98079003c401e380f260789b6755bd5293496fb0b7dc5bd103c521ecc1e5c0edf03a881ec6cec426d80f4765da0a685be444db03a780eda07a003d195e0c3c4d6f890fc1662a08008bff6cd1226dc09b804dd03a703a7c0ed8076e079f01e880f516d1a1e9e0fdf10ed16d343c9d49a4b79c87e0a47b4bdc2cb2965d9163e0ebe077b01df00fe05970b6895b7542d481710b76a5baa44db03a780eda07a003d181ea40f580f2f6d0aa11300bc21e260ac80eb603bc03cfc0fc407e807eb01ec9b42a844c02f08f1eadbc21130b7285ba547ff5b8aadce22c7c0ebc0ef703d101f840fe2079042f0d9cdadc522f380eca078203d403f3c0fe05b8b0f29089f074b83a7c1d6e0ebe03b301da40e9a85e1b42b05e1b3930bff4334b49a4b6f25b7e464f819400cdc0ecf03c281e555ae0333a97b84c1f2921148f4b2cb66020ffb30be0f660f2e03dc4862adb101ed01e5e07b203daa3d790f5c875203b803dbc33148de6437b2379c1bdc0701038505c80434c1eda0802844e0c1e81114089218320c8401f940ec20fef07bfa10591bcc86f646f3837b80e02070a0b90061c037101fda0bc3670a0ac69d960d0cbf7e328098f00389b69e8c7641020181d6542b67e5b412d9d59a082e2164a83f656cf40bc43c7eb15885e0044f07ec82002134809a604d4026a81610b6568ebe077b01f88080c0409078fb62b1086443ce0958866a6d7236c410ad20ad603bc05c190d38869e469fb63d40d040686034401ef50dc006d90378014e42dae186f588603f3918fe0f8f423628498200a12b1b5d01706434e21a791a7ed8f5034101a180d100d4e037001a140db206f00b6b861bd0c9cb10c063f818e860ce84320df2962b108a60454022a81d850eac8754429b0556d0e02870246f381bd40e3a0e3730570e97076b362b1089b2ddeb5b48479074b81de00f040786076fa3b590ac6484b96eb1706434e21a791a7e8682034301a200dc006d9037816af90eb8077a07eb81ec91e3c8563029d01130a804911e02ee817802e060fce43f2a1ef522c75336b2ec5ab350c0162b10ed4076143a9244780a74310c0b81bc9683a6888f6c5642c7c1d7e0ef703be81f8c0fe45a934269013540b081706434e21a791a7e8682034301a201a9c06e0036c81bc08b02d8f50b6b819350c9cb10c063f8c19d08650dc2b4ec85dd2d4321414b51805e205df544682f08b4790f208432776707904226d02aad42224fa2c0c17883c8519cc45c8460f23a183e3d0fb287bd5bd987d082e358ce8322027dc1bce071d0a5d5a5b43bd165e473288f1e42b1965d8b2f487e5431604479113c06d94343017980d3c0dde17a7a85890ab20ab7072b21f650fa086f8024d0245cc9ace651b2ec5a5643b0b694ad27562b1b4a40efe03f6d9ae844f1693cb2f36706b2f21d36080284ac6c562104408a604562cbc965e90c58111e43b1a36bd425a068202cd01b4c17fc85ec10c8a1719799c10050c0089be04df81d401dbc07a103d5168747328d97603d2a14e8b2f2078942b181368143c8713438aa1c591bce0dee037c01c200e060e0f05c781794835410c8b42c0f2f6bc18b2700f12844d0f4b5976321104014300214c40a640533029a167f5137c09bf027001d401dbc07a103d503cd91e5e87995f32967fd3210844c2cec0789850fa18b2cb4d66e8b3ae59f8475f81f8ec565677cb158877a07eb81ec91e3c87bd47c7b67600fcad9e542c6965a50c580fce42f1822f80b90059a211f59694316119cc1f9c85e345cb0efeb35d074d6cec01d850b94425943160178d7cbcbca2ce1410c8b38059cd2ce4a1d490e9a844e1736a1d850c93670a0f6887904c1eab3b6ce1566e1b382ae6d4324967083064044eb35d05a98b010794b30107b2478f211385cda87e54324c580849f165dacdbc3dbecc4c1005430059af420901da80ec28752426d3c96acd6d96987f7d9a08316162b10ef407e307eb81f950f6487bd42b18136842743f3a0b5206348b010bff6cc0166250c0c07b3429a166280fd8855d031995d5d086459920d830f1f8334ab9b55ae00ccf433d033790ddac1fa0de159710cd359761cca214cc0a6807b56b99b65a50864382f447d05052cb815e81b2ea59762cbc983082e54ce282af0cc950b95185a0b53218ab2e485a91bfacd4c822707ec9bfacb5282998160caf4084322cb5165a2cb4c113a933c172aa01c18c80c922e6d3061040045ffa1034136c09b7026e013741d3e076c03b703cfc0f4407a8020403038b2a08534079736528b1588432b26b59456ca503cb9b15884320319a85eac563651c0bc41e22113c05e00f4959290797362b1086421ba42270b0d40abc2e6d43d22b2689aa050d8690f0608930ce6f1a0cd2853202c1886e95ae02c35143e2b9b50cf52c860b8807a4422758ac84aba14140a6858fd42e1817100f4c87a46c56210c8089a04460cc521e211bcc86f642ae0379c1bdc2da8438081c281a9c86a84354a5c800d040686068701a701abe0d9f035e81b541a6c04a36b5e825bd099004ca026485a000a502c9d0f35055d457d075a077781f800fd207b1429a16350c9a41a79608a5c0e0cd2d8eb436c21b650d08068603580377ac56c19a52dae58de42be82bbcb1c08c76066f26ddd0ddc9515ae5d051d492158c885ffb59580c14d72c4356a1ab90d040684037681b86c65c35dd0d7a86820343036bc2daf5ad20b6a85b4459b47e485ffa19a5acace36271c0325e0cd2851323bba255d0cd2856d066f225bd315a8be702648e085711604851c53b5c6571505f1612ae866942b70337912de8be77053579a42fe25b3cb6bc62b466f412b10cd4d7a045e7017a40bd40bd605eb81d940f04078403d403f3c0fe007f207ff03ffc0ce2587e6c4083dbd0bc6589342b19610c7fb41e510abc587d429981f091fec88be02e4016680b748e5e472fa379c0dea0de6039c81ca4229a63e60a68063302aed7dba4310fefac23a18b00c66111e431903dbd1b5e86d947f7a1a080d0c06d3034f05c180bc6586903ca2bcc50b8657f11fed056302d1161891bce366742ce95ff82d9c18010e0a07130394016cd0b38059d2c2a01841b098478f4288a245c0b1c255a0802873a439e21bd40df40e6e037c866705db410050c0084fe062b0610020b55f6c1eded7e22bdb57f7830021668affc580f6c0d816cd0b4a05a62c1421638b05e8de7039c8d99d0c20891604ef017490a2497810e690600438981ccc0e8c051242e8ae418ffd418016f3231fe4308224586cceb45f06f3855840e26073323d2a18702e8c45356f32914d45af01ce50e748de7037a81ccc1cdc05d242528bb68200a32380b6285b542d3045350c6c0739439e2379c0df40e5e03a181be40b7485b94fde8c7e839421ca51bce06f51b33a1cd0122c174aa804394c47fb2170c0b880fef429d016680b44482d439421ca51bce06f5039881ce41cbe0b7e48a6816e911cee0ae0bba54021ca6217100bc63fbe0d74d50d1aed05052bdb95008ad9238b81cca23fd91fde85c302f181801af70d6b4434303778ad8017c502522166811fe05d24399a1cd10e6a8de7037a837b81bcc0739039481cc00b6298f942dca18a2a83d5ec83ca417740bc405e003ca23fbd11be04da2bd58de3d2e0c97031f9e87c282e183fd9905a859a039421ca51bce06f51b33a397c08b816eaa822579643c181fc40ffa5797985f04d52b5a25b182fe55c683fd55e090eb40eef03bc83cf80fc007e103f481ec5a47a85340319815745730078e43f3217200bcb517a4670182a706ac4f617fe86696bb62327c0ca00ecf03c283c380fe807b8429a018cc0aba06664374a1a080d3817061c1729a550b8656cd1fef5756458f81d741dec077c03d9a14d00c66055d2bab81fb10b8805e01738a1b110d8c8682034301a700daa1706378d571a0fdd040045ffb5ccd136e04dc03a701db00edc07a20797214d00c66055d1c8fa35390d5086a9434101a181a1c069c037681b541bae17062b9b0333d810e85c302e201e99ad9a1e920bc007a46b8d07a6ab9523a580ebc4bdc6b8d07628320813d42954139418ec1472ae308479077b95c6e5bbc2ffd0dc48686035403758142c850a43342333d185c062535b10eff42e456cd826a84a2aa1b159750bc4055e2b80b5bb10ee08534031995ad19dc44f2a27d215b240d0c06e206ef15aec2f8a20682b708fc6117cce0a612aec86203daa18cc0a6856b4677113ca89f4856c9034301b440dc40dde2b5d85f14094684a4503415b847156884aacd23994677113ca89f48565802e195b24ad9856da6b67b5ad10d0c06d1037103778ad7ad6bb2f8b095744b7b5b3dad688686037103778ad7617c50251a5e21c55c1ed00f6c859aad67063303da01ee6b5941a610d348d37434101a180d100daf037681b8ab5ac1a050d0406e0ad7709574256a2478340a343d0d0406880374836da421c1bb2421c1a155c84178ea2bc1001080289574256218b0223c86330325063fd1b5e8db6434101a200d300d0f2b3e81eb95c3e87284394a1ca98e908de7037a837b80b1c0b1606f301c200e1807032b42a22b808b8045e020b225fd084604c8239c8103912de84a4420c815b828f4100509588475446b811a812fe841645ef98b1829c822f8454cc74812218b1c858e0103a438121bd40df80e5f0200a18010b3405b242d20168c082cd6530c210531029a01ed00f7256614316017280bc6c1120b94425943db2170e88a55314ac9285e3aca1068e06afc4588356b5434357413d40c8216c171793391431e02e7c5bbd218908f435390d5286820687036bc0ddb2456ac7a39944298814d0723c877003db2172884b2862c031908a983dac170c0b8805c52b0901ed00f72077003daa1e290f6c84da2b17a2cdc0b45545a0802d5066b12215580ab20ab703d823d7d6c9084980244193d8200a1668aa1e1fa50fc52e4780f5c85a427950105958e48b1602c610dc9aa5c38ff03d82decc7afc14d00c66055d277113ca89f4854df28151568c0fec87fc03c921368abd4891602ce957e4abfc858c231d9b81823c357b8116c07dc42b036b9838121c0d0dea0dee039a038380e540e7f1b212253d0bb216c66d8e047847cb222deaed41005ab7e338e6ae5215800fb8d5d9020b237991bce07010477adb1c11ae0f96540e9517c3e0418010b48046a0477a1c050e068de706f701cb00e5405b602d8ad9150b380c4e2a9704014300241c4082c846a083b259a11bce0c4e0396016d9b22c10050b10058c0537814e48c760f9643e02ce2da8be07dc6ad921692a2ec10050c0085b142ce0552d0c520c4f2ad2810591bccaaef46f38245e872c11a8093059b20c00d57b42c70136809b209af0b9021e450f2c23df038421c2548862c7206f381bd431f28701072f01cc8ab0a1f8a459b02cdc0c20a81f4627011a816fe8b6e08ed040143002168c0b48154b420b25a000c30171d42de8476aa2f01e450b9455292ab621630161e103a563909ec00e02870346f3837b81c1ccea2080284ac6ab1040e958e427b00381a10591bdc0e0e4025040144aba12b10cd28b160537814e40f948f7f6a2f83eddaa5c0416423501260a9e084aa46f3838390e10070d06f701c0c08ea845e1bd4a25fd17cc04c802fe225bd09880586457783379303e8dde46efa1a080d0c0d0e06a701ab40d6a06e0037481a140d6606ac1c728e154795019a21bccd4ec46f38d9211c2f520608b809162a929524823c41c050e04870346f381bd41bdc0708038603838129e84ac44979228c12fea00e1eff05b15a6ea39590b1806f81a6ba383d9c651d210b1918ee0d04068406d781bb40dc206ea908706182a9704014300353b0082c85a40235153c11bce06fd039c953d50b18382b63a4125100b62861a0c2104aa4707a1be01cac54e80b6907010382840e90b1812aa1bccac7246f381630ac7c10050c0085b1430d02cdc0c2084164314811a8b364100509588414023e011f411fc0f0f076ba3bf90f0084da04a7a1c151c1e8de7037c01cd81cad53320a72e2620c0085a20fc5a2edd4322861a0627954b8200a12b10bba05e005df152d508f8047d076ba3bf90f00859a0fc5a13681cac97f8129f502a2a57214d0723c87b543c52a1183db412b1a88c85c302e295200a4d287f6426d152486fe0ac72081d22c3c0b140701438121c0d1bce06f506f701c200e180e0e19d42245808b8094f44979ffc825621620162c058c2434868350e0a870647072379c0dea0dee038401c300e06376004bfa1179006d51780f6c98ff03fe09e0d0aba04da2a22a1688a8e0858c0dc9318ec341a859d1a0d85b4982f351a567c0859d06f38d369116ccf4667b4b41b13d802c3c0ac0342543ee2379ca8be07016603383a71a9059aa8af041646f32379c0e0a095661be04aa8200a12b13f1687284394a1ca98e908de7037a837b80b1c0588058b037980e10070c0381b82a9cdfbb10aa1e151000f8087fc1d922783aa1e83c590a7344528c7720b60b18058d1ab881f010ff83b224f0704d2026a816100b0a17066a0121a710d3c8d3f42ee81780177c0bf6034101a180d1006e0036c81bc0223c16fa1886061bd18fe43702a0b0c3a41e2c879153c1a3c5d0a6cdd561e1e0770476ba1e0140341dca0802850529ffa10500edc077c078703c3ca80e48621dfd05a9029d01e01a7e54b1684b30da20b08058527d21706a8bb214c40a640533029a8161415fc058102c194e190b8605c429ce53e888a6a1ce51bce0728905b060044eb81180143e852344fb9fefa9f203dfd0f884d6a0f81060069d381e901fdc076003f201fe40efc07ec03e521fd930e007f8045f1205848582c7213ac011d90e0287024381a379c0dea0dee037e81c200e300731037e01c301cfe172029d901e45a4d253b729dc22c3c0b1453a3594a214380c88767ea7686416105c09d7059f4cf58200b258420b41005095885631661321c44da2041648929253812fec9495d4753a5688a07fca9a40e45a30c410050c008416594a227d80c881942143f04014300219a90b24059407bf21f251fbc87ed4236022f89dea84764380a1c091bce06f503840397c2e400b76433c4394a8d614de5163e07a203f081fc4a05485e202e5109650c580632230c07eda962216a4a68c85dd02f114dada6e007c428bc0f16a9b4a163409b4172043cb2cb283e7145e078bc180159928636031a811b0a6c453470c210600433522fbc0ca40654033801e590ac648690d06a1c150e0c8e0e46f381bd41bdc0708038601cd00e700703242a06404664885f205af85d182c6bc4e9c460739a9a1a3f9c797a1fbaa6788f4f087da1b4d0d040daf088f520a820034cb8a658881703c301dc51dcc85ca212cb1c301dac8563026d0179a98f4100108154b22a634532447ab81e590b9442595942018b17d0d4b210f30879a43c42158c09b4f04a261011630ca0245d0c96c255d0cd2893e2971a2b381e7c07ea07c721ef10b9442594316018b418be111e46d7a1b611b6c8682034201a200d3006a3035a81b4c0d4c06b80687817f917cc52f642b082afc1f3ebeb743312c329c970f140788618e40ca021f610e26bf9b06f3813e01bcc073602a6a1539664885e3048f819707ec61772a5ba52c847ab81e610f34bc4e7a110abf29642100117fe84dc026f010140810079d51e894b290d040689034c01b4c088205fe52e00b73542fc1a701ade661e0b94425943160178d7c7c255d0958cbdc260f930bca4ca858d0587816280ac60561055f9499ca47a5269293f01e450f4807f907bfa1f4d8f36527f43168317c0c92111e4c1e2b9b51b5e86d9436d285a90bd8068203430343817cc06a3035a81b300da6069e06ef01ad0338c21e21618a1fd930e0484c045f044c94fde070143812379c0dea070c29421189511fe04c204c7c788853f017b9094484c0048fa25f82e5411b820022ffd0cd2c8624319026dc09b804de03c421e7596400cde4376a1bb90de08682034201a200d6a06b8069faed382f0017883c8c1fb10bc1490aa49e85dd02f0017880f2287f903e523dfd09b42cc26434868350e0a870647072379c0dea0dee038401c300e064854870352422925a1fa8a40d48faa48c524747ab921883fcd47ee91f5490d90c48f57a47107f9a47107e003f62b0d8a3e6b9c6a4768f3e243107e4a91c01e2090c41e4608008bff6906a137009bc0604060701e910f30879a431901e99117c521e02ff3488d0d040db703700ba317d872c860d380d6f06cf8ba88171ccc460da686d4436aa1b590d0406840343034380d380d6f037681ad80db80d160354037580dc6bb8a90c40f7f69048172a12cc18b031be18e43147093e28fda255d0cd28ace056783cf80fc0095f0259019b2269c100117fed1ea42c8016440fd8ac3602d521b110d8c8d8e434101a181a1c06ed06eb90220667c100117fe8600426d01728a362c8624319026dc09bc0405020401e990f30879a445f0b309a3a22546079ba275865069349430c027de0c5c255d0cac51b905ff217f95e2e84c228dea15010d6a86b646b721a080d08068603610607d0d8a06e1036ec09e879ba275815be3d2d6f3d06d4436aa1a100d0c06c0068b01b186fb50d420f4807ca47bfb09650c58b30a17fe8669460781820193c0c9f0328019440cda066e076781e140fe8060203e6a1f0da2fa0cce4374a1ba91bac86ec434101a100d0c0688034081a701ade06a4035b01b541a6e2c3202ff23eb90ac209d628bf01fe159200795426d04d2513cc04fa333f3c4e798705dd02f0017880ff087955e070158e37c42ffd0cd2cd6842d49451d181e0608064f0327c0ca006510336819b81d9e078503fa0181419ac514928b02158c0a75439e0f2a84d502f10157849288cce431601ba55ae08682034081a701ade17b2029d14538171e480f1fef0957455f83ef958ae196f12df05c327fc0ff782003445ca26a5137289ea20580ed0513342e193fe03b14100198565113420601e18a249212e0e9c076ca227075e077bd11384abb44a1096a512d42b18179a88e41d3109aa05e2189ea18b230c530aca22687862390215580ac60561076b21dd109aa05e223cdbebca88c930aca231444e0ed0ecae0f0d1c820ff485c6029d11d22416d30aca1d484d2026a0135409ac058202c205c190d388682034601ab4a20285c305fb140a4a1e53e92a1f68b1f07f383c7d0fdc8b8fa00350f227d2217740a74502a1bab2158ca07ed0e8909707a207ab81e2142c2079843d32158c0a74f042a0320b8fa1c905c60ff905e61e0746f883828956820022ffd0b9450a74206826dc09ba07a207ab83038a180862ca1ab2f1c18a2143385ff4178c5eb0872846f381c200a741720671d06d3436a21b550d040684034301a701ade06ed035b01b701a2c06a806eb2ee283d321668a16a50b742ee817880f10bc0e02b1c7e59356142b653bc15580abc0ab703c423cdd8fca8917281024a8a5df32efca00aa3d1029d090123a94255d17fe8669684521818a05285e202af1406872524bbe680f82ff90bfc9bc64262013083740068202c3233790d3006e9037721289199e868402a601ba065fd4138664a4ce242ee940a8a07e079243cb0ec5d0b34482d639021ca10e52855602c6016280ac2182e46f381bd40f188de60384038dc1cbe2007431d1415ca0b6840142562184418ec0f1668310148d16ee89d705efd05e8200a12b108c00461020b225fd126eceb6689239e261bd8e78c2fec255d17fe86011cf125c0c662638ac2465919384b7c18b0223cc61b036ca1a180d3c0dde28200bd3d0aac502a239021e598fca1ff20bbabe860ac647204200a18010cd48653032a118ec0b44486902d8a16744f24841646f3812640e0a0bb74d06a39b9328a652a77661e42163e0fe7078fa158c0bcc463b17ac292a18b8e04d8720906d6577c03438979c06e30c9b062c701305c302e29404d163e0fe727fc07eea7ff11604a018858c02b181e490f2d35aa8b02483943cb21ff10a7404da02f2b7f083d103d5c0f1087a652020158c0a75203e0bc4055e27f921e881eae07a65202014e88e90242c16390178cc7cc255d923c4ee2277393ca89f484fe1425693f9c9dd84f6a0b0d0be727c033e6970428682032f458784aba2ffd0cd2896f67dfb3e690aec065e02c3215b40988056e240231ec90bf88682033e01a380d4a0d5606af836bc8fbc8513088f0b5510924484806eb213e10d0c060103711359c64bc255d17fe866967cd233790dda86ee46ef21a080d080686037001ba40da00dbf036c91cf15aa8911e065f018290be8061302fe2325d09881fa70c87069c434f234fd0d040686034401b800dd206d90378484384aba19a59efa862d062f8447936ee8daf436c21b650d040684034301a601a5e069e27c0025bd9f06867e067b016190adb201208008957678a05fc84aba12b417cee04a12aecf2702c333d65095a4f6a45f3817f17042b81262efa1a180d0406cd436c837580dda06840370c84384aba2ffd0cd28cde62ae81bb51bbc85fc434101a18132c06981c0fb1cf109448601053fbca884aba19a59e98856d04b7a1a710d3a8682034201ba4702486d017468ccf8334b3d0419bc86ed437721a080d0806cc03681177c0be817f20cd2cf3a434101b309008c5df067b05fc82002255d0cd28d2e034e025bd098204c402fe233d850f886ec4344034dc0944cf1109490d77435eb3b7c35f4100112ae866942be93bb09e20867e067b817f150f886e946eb21bb10d0406860344034b870428d37111ca130809448425092b09574334a33790dda86ee46ef21bc10d040684034301a200d3006a3037481ba08e788d3f0667a25bd9df08caf0240920347d4a8a0e17febca843008cbf8200a18010b24059407ef23df9117c36634bda05ba84aba12b40af004cc22ae85fca6d6937549d764ebc6765ced88369a1b550dac86820343034381b5e06ed06eb01b8e421c19a59da8ce48467bc78784aba19a519bc86ee437821a100d1006d0069fc83084aba19a50af004cc0265033790dda8dde434101a180d3006d3239e212890b9817f278173aae0800865823cd8121443348668425121ba50dd48425034101a10088286b2035b01065624c100512ae8bff4300219a59b5e4e57066f335850dda86ee46ef21bc10c020682034201a180d1006980350035dc1afe0d96037001ba40d6006d0034281b241a7e05864667a81a10b92065c0312818849b6a0c97431d1359d0a3448330be4014e812dece6445f3017e40b9c84840220a108c9cdc859302ca01f2508d80b7e4398af57839941005907287fc43e723ebd1f7ec8161639013e82968287a080084014300219a90bf8b8b442f60247c084a4de00220b20e5105d37ba12ae8bff4334b38b89c9086820374819a1199e8cae067b019740bf8860a42f697c484aba2ffd0cd28681034e01b2012de85ed02fe233d80cf8287c4375237590dd88684034301a200d800d970371034dc9b788c975034218526dac100112ae8bff425682f9c0bf885ec270aa1a080d420daf03788a0880c148cae033431db10dd8cdb30344034dc094484250220a106a3e4c10010802895745ffa18010cd2866a434c01ae81aee06e00374816190cd08ccf456f232b80b98065c032e819e80c1484a242522325d0db0891f0212813240c7405180342011050d60082e0c56814e89bc04839432a81ff10f9c8fbf42bc811b00b442c72027d0154d082c87264218a1be06ffc10050c00859202ca03f790f928fb642dca15e409f4193f1cbd09574324018b418be111e4dbba36bd0db086d9436d31dd50d0406840343034381afe0d96035101bc80d3c06ca26da936f012de85789b7505ed0241178085f3833f99b66066202e48b9e8200210682cc410010908093f19ed844182b082afc7cf5362c080089574334b1ee89056287c4374a1ba90dd88682034201a200d02069c0359035bc0d9006ed06cb834dc14ec0cde503432c810aec05c90213065b80882c73104b7a10680bda173a0cd2862d088f236bd0db086d9436d21a080d080686068701a600dd20d1e035301ac00d700d5706ef01ad09ad80a76066f31ee80aec47b24cb711f6c7f3604f84289c848832c11ee866751d204864b87e9a6f354618eea00c436e219740d0806ea199f0669466f26ddd783a1bb60b081706434e21a791a7e8682034301a200dc006e9036c81bc26854172a69152f395d762ef81dea85fe820022ffd90c4859002c88101808122e715bf981b110d8c8682034301bb40daa06e20de3217f90b000ab71df04b6485ffa19a5181e0608064f0327c0ca006510336819b81d9e078503fa0181419ac07f842e2018c80bc025a362e40665a5ee1307c985e4c2b262c932400cd2cd0842c205c190d38869e469fa1a080d0c0688037001ba40db206f00667b34290b8817890c9b07a403f64843a66c01e900ff207ed03f601fd999c485c302e2814e84858248e1639133d10aac056302b082afc93a01e4693bc108a0cd2cce8267508a2898da8fb746bbb16290d04065e303d4b48449f494282af01564156e494207dbb1cb03e9c9ab086ccb16410962e5312ef0068202c002ff972be17fa0b8826ac2660121893788ae71436221b150d8c8d8e434101a100d0c0d0e037681ab80dcc06d506eb86f1917fc85fe42c002addcaac100117fe840d04db8137009ba04de03d103d5c080a0408030203038994c855602b082afc72520f3743ceb2c8094ee994742ba06234979c19369946cb48449f4bd8a64a8255d0f4cca7765df32f280adc0a36429d02e380986476205ff2bbe03cd41564156e079d479bab4383d3418b0586c21db088f236bd0db086d9434101a100d0c0d77037901a781bbc1706243101fe40fda4c7617a7a1fd90aac0559055b83edd5a1c1f4e0b86064803fb214e84858248e1639131b50aad319632f2213211450b1d00f948f7f47dbadecc3e9c19a50ac20abf03e9a3edd19bc865e02bb033f90b0c8be702b690a982ee930749858862c161b02ffd0bc005e20331818b418be066403d201fe40fda079143052158c90d20daf436c21b6597ca4bdd034101a100d0c07ca47bfa35dc0de4069e06ef05c180cd28cde4b8702bbc19fc858645f3815b8854c3d3c1fbe48621fdd4c2a43f0c5c6a60c2134809aa170642f001e900fda07ec03c8a5c0c0ac721ce0800881796ef05c403f6817880f228563913105e002f101e900ff207ed03f601e450ac6486925ed12f741efe97030c068cc4c8db6a05143fb32f940f949716643001b810dc28682034201a381b5e06ae233a21564156e0fb743e9ac55c093409170bb5a12a50b1c070543832379c0dea4886437e020b8167c04ed0c02222b8211518e4341a994a438421c291bce0dee0389c75a829c485982002102a5bcc17800f492dca0800cb7c420681d380ed807a207ab81e910b8826ac979b4b250cd307a6653ba28ba5e041ab50d5c8d5e434101a100d0c06c2036281b040b426eb20a752eae08b12ed20cd2b144178e0193517fc86d5577c01a1896428dd64829095742568c58062a0215a58a4a1ab55df00682378d04da05c7090b058e4248e089921c050e04870346f381bd41bdc06fd038401cc40e180710072f838381cfe4b9525c24b93848b017904ab410050958860064b30105912fe846a024b125240954894e430822e7c0ba0061849d704014256329c008bc041644bfa12580bc812aa0800cb7725ba2205890c41d820800840c2431077ea5b7a17100ff207ed03f6492ea5b58e5310fd8cb3f5ce3057e02c002adc96c8453703fc81fb649741fb13788ae71436221b150d8c8d8e434101a100d0c0d0e037681ab80dcc06d506eb82ff972aa17fa5ce286c4436321a080d0c06ed036a81b8819bcb13e0bfd4b3d43f003f7c0fd88f1f42f0017105ce2855e036228ae83634100117feca3e44db813780e9c076c079f01e881e9e0f57030201e210f4885e202af017104d582e7a5c94814e818fe4a9a258f4ad3a590a19f00cf416cd0bfd18840cd30576032f15658200a1e9994ee88be022f02e3848582c7212470105908d44afc089929ec00e0287024381a379c0dea0dee037e81c600e62070c03880397c1cfe05152551924509552879a42b082afe541c18010b120b1702c685c810e1087094385238591bce06f506f701be00e42073e038f01cc81c7e071a028a8297c0f34cadf461b018410c5005c145f30bbe02ff41801191c0a1e4314813f018dc879d429e818640ae80a8e0ca38f378200a1e99171c2c722564a10592e40846a038424e8423b41005171c242c1639092382264a7b0020b21c050e04870342350379c0dea0dee037e81c600e3a0731038601c401cbe0e7f255192aa5161e058a02b082afc0a1a0f376524079d8200a2879657684300517125991b4c12b10c00850e061b0caed0c208a2e24a4925984bfc1005103c4a70253ea16240b1a172043842379c1bee070103d322cf865768b8e023b211b00f34ca8102112143009da2a3e079badecc3cec23fc123c0f3742b64a76a538a23fc123c0f37653b215b066161e620cd2858642a0219f431161ad694a129be08b81e9a0f4c8600459f0caed145c1132521602e380e028702650c0379c0dea0e3e039201bf06802042243082143009da0c4f079ba14f00aa8056c03cea161915ce057410a4079a828701e99167c045c021121bf10dea070222650530023a21e690a2c070242ba01bd4328e0e37051f8798a43103fb80ec007e403fc81fb40efc07915992a17880abc05c302e281fd90a742c721247128a90ac20abf93a1040164e222078105c0b3e022e1277893fcca1842c4826bc2e4087084384a379c0dea0df7038249ce825621801191c11324380a1c090e068de7037a837b80e100731037e01c300e680e8e073f8d00408448c6e4276818a0189c492d6455a2eba49541801191c49e7089921c050e04870346f381bd41bdc0e3e039201bf01cfe34010211231b90a1804ed062781f4d0a780554939f05890b9021c210e128de7037a837dc0e7c072593ad0400447f824789390c7a143e9a10948f361292191c34010211231b909da391903e9b20ac7dbc247c093cc9c802112143009daa8fa11fe091e025131e6c3e9c10050c008c8e020b211a8931e8589058b85c810e10870943852379c0dea0dee038081c840e66073e037f01c780e640e3f023b222f81efec9980637218a40c500c4e24a2214c00b828b7f448f81f2916dc0b6f24cd223fc8f0a128a175e05d80ba50600461b01864143c84fc029e83edd151c482b0fa704014256218010cd48c8e089929ec00e0287024381a379c0dea0dee037e81c340e30073103a281d200e180710071b8397c1cfe4961028a9259812fec91424a4831b9186c0a1e442f010c092d28cdf032323698335219d570bc674a0c008bdf022f0a1002d05248e095886004647022f8929c0c6e43149251192920a1e448f825fd13ac0bdf02b881f4d131ec79b047f84a28300230d831a88a1e49b805168256218010c500c4e2495818010c53221e0f22c92e42690161090c21706434e21a791a7e8682034301a200dc006e9036c81bc0908685dd05fb05c0e439ca1de489c25fd099c099f0b8304ac4335212e017be05d55276233b865bc1801191c0c6e4279018a450f41a251a2c8d17434101a181a1c0daf037681b881baf210e13ece20691120f7f644c05c0c6626180d0c180100108028957636da81450fecc8692464a16240b1c194a426c01c210e128de7037a837dc0e0a073e037f12388082cc86e19c98108c0f9484a94207321802e2c8917045781b810dc287d3643b81a080d080ab704b7a1a380d5d18c60800882e048b02cf8081c84a94212012681f6e8559246581f2991a488ae0238b1754348c1801191c04225a008143018dc8c4e429d05740ce6373282002255d09589a0d4382a1c191bce06f5038401c34910c86fc038601cd01d1c082e048b02cf8081c84242451922ac12fe84c802fb025bd90b4045803e532180238c19a9117e0bdf0b670d004131e85d646778cb7825621268125e0fb744bfa1300117e0bdf0854a5b3871581f4e080284ac42e181fd93060053a026d041c4226487014381a379c1bdc0708070738378517060c243a418a0218c100108028416421182d3c0932040e4417921d9098010a9643b81f2913ec046e5de148605df30600643933ad826d0d1a8d06c3059a2bc275c08c00b3e2d3f0401420b2ce4c169e09f667250de6437b2379c1bdc0705038506528d06c17122d741354c1841a450d288682034401bb40dc8c43215ee7fde31be194a1d9c2681487041c16080284ac5368822f831a2b19444bfa24591f642e383fb416a48e4085c3907304004321062b55d78842808cd0bff4334ab551223c0668466f219740cf4060a43098c97a391a4535551a0e7646f701c2a40c4255d905e8aee0e56477682c321460294c16680bc67e2e0cd2c827432f032fa3ffc19a58b140ccf4374a37590d0406860376833790aec058642b685ef8704284858ff7053a0b9039168389a1c551bce0dee06f301c200e07188a0802c7590c0104004376a3779450686820343013a00d30068530b506e503748333d199c8c5f0cb30cde4dbba3779195f1ece08008957432c11e6c199cc73c4251212910dd286ea43430109409220682034201a788f42896f435901ad80832056d8c4b05e68c79060042d1816900c20c7910b5f87398359035bc14ec2a7a12ae8ccf56aa2317c0c900daf436c21b6536ee8682034201a181aee06f2034f0161919fc856e585b040045ffa1ba50dd48682034201a040d900daf06cb810390b92060a4242032b85cf419a50cbc0cbe066f26ddd1bbc8cae0343473ca3d421a080dd22d54436c21b690d080d0e035c01ad23d341ac81ade0a760a9d04014b6aa105950981c4a0800840e4340a1a080d120698331d0698469ba1a080d100daf037681bb0223c2878603d8ccf8200b1e283004387c0e2605114288214e027942cdc166c4d36596625fe0d0406e950f90698434d31df90d04068602b705ef9c10c19a50d30869a434101a180dda06bd16d48cde92a105fc86d7a1b651b6c8682034301a200d30069e0687a068943c31cf10dd286ec434301a080d10069e0340834dd034484fd2e40870843852379c1bdc0713037b039d8cbcc90b058e4248e23a921445166e0b362a2304014300290b058e4248e028931d200b6485a302d21834839528f7d1bdc04d90381b73583942395d1bce06fa06f301ce41c5cb1d20db20dd6088f287882002255d0db28db6434301a200d3c0d0f8e5b040044aba1a040d383842081d2910146b25c800e26871546f3837b81bcc07036fa9044e8c310ab702ac8f9ea2f59182408008957637d211e811ec0eff638091c288e244711189e918f076b51c390bc40ed6631da191a31903b590abc0c5f8e050bff42ee817981dac855e0ccbae5310c24062d42b104320c9d215780bc404a45ca62526034c51944664b1b8e70048401430021638329487084384a1c295220333546f381bd41bdc0713038901bd81cec19790288a10c018ae14128db0c6c8022711b6d5e4ebc134344a9d7868b4ec5d6d0684c0760b436842ee91b41113c463b22d4214e043221f020f248f16429c11b2532cc8de646f3b894a307c6109028acc4c2e06180d0219017280bc604004200a255d0958c69803c9318410e508729472ba379c0dea06fa06f301bf40e100739037e038b832f20f174b8b21b810dc286e4434101a100d10068e06d781ab80d284674455b815640f18878d62ef222b808b008af8ba7040044abb19b52e2c86e04370a1b910d040684034401a380d420daf035701a508ce8857e055b815648cbc31090d06a1c151bce0de6037e8b6b58ceac5de422c022bc08e0096f420721095a22417183ee518c5b9941ca11cae8de7037d037980e73194a8cc4994a438421c291bce0dee038981ca00dec0e760cbcc60a98849182914dc3c217003058e0ca5213600e10870a46f3837b80e260728037b039d858e8c58e1c5c65e68c46893e044f462884aba19a5095a0458232121a080d220d7718a4a651d1a3c857631f9068e0c0fac5250aec06934a109947902921ca13f78c4260e0a8e0f46f381be01bcc0739038b1979829d462682002255d095a056e022c0c5250b0c8471429345cd829d0a1dd7b041369bf941511628a15160b9518862e40df528c30996646f32379c0e50461a42f1461783c92178d0d3c178d7d0c1578223c8c5f0316860f142d4ac475e2f20520f250728472ba379c0df40de6664320521f2d095742690134c09a804d502c2011388bf2c5fc04b7a1a790d0c06d9223d0ed6429d017957a8517d91dac853a7007095744b7a1a712e060682029d117b5376c85dd700507925e080f16831604535551a073946f381ca08b9445e1426a890c83c94cc940bc717323eec255e080298044238a20b808c6041642d30127409f810c60d040daf3009096f4207213200846097f4bb704169e0b16d283c9217191f9424f850eef03a72485c1a091292a212ae866942b2015940acc0ace056783adc1e7c07a003f001fa40fd404b222d3916308b60c5af55468ad500f1c85e5781d45ad03f2217822c6c14e856a8078e444f017940b44cd120b8605c4152901f990fc8844e02d1014e84886248e16390b1d81f3e8ab722c78a4a90a24851142690136809c409e603c72a53ca87416340bc6e0ae0c6516020ac62b540f1d0d77435ea1a080d0c0daf06eb2d5484aba1d441dbe25be0efb12fe08008957619e215580b06058402bf016008a6e889f0229012d4096c0e96074f03ad80ebc076503b40100c12bc05ca1cca215780ab20ab703a621d611d5c891722af914e48a7e2ffa0c2245590ec5066942f72337934781b320bc8049a10e10180162ae04a94382a1c191bce06f5038401c900e72070c0ca50184109fa0660112da15554da2058803a9a287918ec04e22489453c032731430326c1b850d0806cd0bdd06d54993c35a82002255d8a0884790259812d01d2e076d03bc03bdc0f0404040257114a00abc3b5a0aba0edf422603bfd8a20c50b0327231d80ee28559055b814e00eec877442f20245c09343157056f8275809528a1e427d013f18e0d142c0c9c864d42e510d261a7c1b850dc68684068701b340dac1aa017fd040045ffb115c89d890fb562721b4d0da886d5436b21a080d0806860687036bc0d8006c60371819350c4405ac42d5210680b95064a12ae86696252313490ac80ace056783adc0ef207a003f083f3c0fd4095f0259019b089b4c4d5595b07b154a801e3989a6a4954340a91f4341c136a156c2ffd0cd2c3684c0685de0492a05fe625f019350cf82037431110d9019bc85aa4376a1a081afe3bfc497343850f21095745ffa1b810dc286e2502d81a080d0806860347035581abe0daf035701b000d8c060a525c90e010b5486261e0b218880a288a5744cbb758a24d90da112ae8bff4334a257c0964066c224a448d84aba19a588f8895f0259019b0891c86e04371a1a081a1c0d9f036b146985ffa1935890605fe4369a1b550d04068606d781b1840e6182a33928682036201b300da60bfe535985ee8c06881442ef00bfe42ff311d041eaa6ae50cf040045ffa1b810dc286e2502d81a080d0806860347035581abe0daf035701b000d8c060a61c0216b10b5a8622031301680083c0837051b214515e2a046614af095745ffa19a50c0244351352043ec17fc85fe6220231d88760864e456781b850dc4a043034201a180d1a06ae03631101c2d6c255d17fe866961b4212c80cd822560327218500b5a99ca0d8904ac42191107912fc056403ae01de80f4207e303f403f5c664a0f1e61b425de0301a3849124a81ec90a74211f026d0def07e75100d18ec064e437021b850dc486e3434101a100d0c0d0e034081b080d1a06ae036301b58492a0bfe44aba2ffd498405aa461782cbc0a3c84c308b30401430030fed0b24077d03f081fc4664b0dea87c486e04371a1a081a1c0681036b0b2b421f64368475b81de40f400fcf04aba19a5159c0acf03f50257c0964066c03de21ec50a70a34217fe864e431d0185087a843d821b422f380f0607a987ab077903d003f3c0abb0f4a1d6e076686d109574334b0efc86d08ace056781fa812be04b2033601ec50a7428d04340a1a0d0d040684036201b0d73dc1ff821f687c143fd23db90da68538034101a0448ee0793445f0136865060ab70fab0bff463b01939248886e2461781a19130410050c0089be04df813800ea00ede03d501e651e6c844c7ccd04014300226f8137e04e003d501e651e9c8f3642363841833521fc80fea0fde43e4b0dc16f3c86450fb787018389a1c591bce06f803840383dd9c43afc0fe441c00f69111f6f3f1b86766f04004207216640b4016aa0912d9222ef072d60802860042c9816500b2a0ebf03f90edfc3c8414e814de3d7a0802860042c9816501fbc8f7e43e4a14d9d9dc9ab0664b0d06664a330f66210bff4334a1b110d8c86820343036bc0dda06e2101d060a8369a1b510dac86820342034381b5e06c0037190648326c21fc2d6ce7892df486ed4341035fc0d89064a0cd28daf436ca1a080d0c06cc036983778e4f4ca5c6620879003c483b5d985c100112ae8bff42e51096485f684b5025b0100c101c095e218c0333d0dd286ea46eb2375d0d0406840343034381b5e0dbe037681b000d9a06d50371036380c9aa84720c9218040c8685ee0dd00bf785ffa19a5860c86e04370a1b890d040684034301b081b5e06ed037301b181bac0668603d90b3866f42ffd0cd2864e4326a19e80c420669466f26ddd0dda8c76378f0bff614d0333d0cd0c2a921780e53132688d77435e30a8035f4100112ae8bff4334a134809a604d4026a8135815fe05822165a12cc101e42dc0327219350c26067a03109b7785ffa1b810dc286e2434101a100d0c06c206d781bb40dcc06c6203d89c590cba0659430b3bfe84aba19a585588564056702b3c1d6e077903d001f841f9e07ea033601e39855a07b1615aa1b810dc48682034301a05647c2ffd0c9c864d4309818840c14abf50df2bc1b829d42648b8321a712e066f1e12ae8bff4334a2f3c0bd00bf74369a1b510dac86820342034381b5e06e60371b93884aba19a50dd286ea46eb2375d0d0406840343034380d02069c0361036bc0d8006bd036a81b880d520d8e03272193584b684d202698135009aa04d6057f8160884f28bcf02f40bf784aba19a584c28564056702b3c1d6e0eef03bc81e800fc20fcf03f5019b00f1cc26503d8a87700ac6393428fb1be54bd3050510ee0158ca3ec100117fe97064202106490c030262326810fb729905310299014cc0a68053502c282bf80b0205831fd7106c0846a4232423c83a580ef20783077f21dc18166c1f503410333d0d02069c06eb21bb10d0c0688036a834dc0bfcac90202683b5d0898ca3e1d6e076620d68761a0f9b08890ec8078103d481fc40f828f6e487da3fb9835086d3422601a080f268681841d09574334b07d50eb40eef03d001f840964066c03f221ec50f78c00e50ee210c8840a868203408367c28d286d4436aa1a100d0c06c0034d01b181bac40520cd10bff434c035fc0d8806e902d6216b50cd08624030b05bca02941a080d1006980369834fd648d0635347902ce080286004667a1ba50dd48dd646eba1bb10d0406840343034380d100681034e01b080dda06cd036e01b540dc40d8e069b843ec17fc85fe60e4106fd137c09bf027003a780eda07a003d501e950f328f36564803d390f12846c026d384183af03bdc0fc207f203f6a1ed15920079042263bb384abafe708362c1b303b003fbc0efc07ca47bfb03bd08642d7030610669604f0cdea05e87b582b201fa00fcac0b3434101b080dda418d8193400e20cc905d50d30869a469ba1a080d0c0688037681b540dd810fb0667b06183344255d096c095e20c70333d0dd4bfd71bad0bff4305216640c4416aa82ec41862078866883002323831d886104aa38c6ea043a1b4d0da886d6434101a101a1c0daf037301b8c80f60bff4334a33790cb2867a22a738080ddb040044aba2ffd8268847a047b023dc0968078202020203c0efc8ee65f5e212880ac604da20a13051c0cd0c1544376a37790d040686034481b100db2087f02d6216b50c4806160c15066960a7a1a080da63f0e0bfd0d6f06d7901ec0ee889d609a4a279809f465120dd28dd6434101a180ddb0222199e86e9437521a080d080d6f035b02a780eec84fa09a4a138813ac05400ee9066a608da339c0ffc07f96026902cd0d040681034e01ac80d840daf0376902f0199e8dd6434301b540bfcac9003cb21ff109b405e43a4f0bff4334b034c1fdc0fef03e5303bd8208410a4341036bc0dda40f103342f2ac0c14861378970bff436981b800dca06e9205086688334b03d90dda8dde434101a180da606e0037281ba40db205fe4334233da052c19a581e20668603dafc390b5437590d0d0222199e86e94375237590d040684034301ac81ade06ed035b01b340db806d5037102ff90bfc87f65247100ac14ec07d342b082758143c89e6027d015387dbd013480f040b3434101a040d6406c206d781bb481780ccf4375237591bae86840343034380db806d50371036380bfcc09e303f4088434301b040d8c0dd603343014880f60a76812b0669436981b800dca06e902ff2333d0cd08cf6066f237790d0c06d92051232bc2272200c192d0bff5e55819650c26f11217fe86695f61a19f00c020c96430a016a9498416b608008bff6043102210d0c06c606eb019a17956060a430b016a9498216b60daa3f0f0bfd0957603d819a10dd48dd6434201a180d6c1a19436a8b1002a142ffd0cd28caf5b0d0bce07cba43ed0da686d4436aa1a080d080686034081b000d8c0dd60667a19a10cac405203c9a136880b607dd427d04d2513ac04ec09d221f550c3c0caf589d054a065f0b139195e05e403eaa683515be091750a70400523b812910b5a841d6fb5040042b181584157e4022434101a040d3806ed201d291dc094884a3601e21f750faa84927fe52cd516772e6d83c9860b90f18c0254375237590d080686035b01b340db806d5037102ff90bfc8bff4334a33797d8686010657bed18334a333d0cbc337a0cd286d30374843ec0bfc8ccf4334233d819bc8dde437821a180d100685069f8b240305c878c465f032bcdbbc255d0cd2896e056702b3c0eb40eef07e781fa812be04b2033601f911f1cbfe942b181584157e078e47cfa1f617fe23808020021a041ade24771fcdb8aa8241840e834c234dd0d04068806d781bb0199ebca00cd1147d458b813682e40878e438421c291bce0dee038981c841c7e3fb142a5014f47fa68699434d21a100d0c06cd036a9c1f82002feed0d0406a3035a81b100dd20ccf433421958434a0f9f5e81232bc0db08db6562a01a100d100540435c0343c09063f9b081d04004340835bc51a03f9b02522103911fe048310388f9f83ec213e8781eb0b212ae866942d48fe5d1b5e86d9434101a180d9806d303748377821f60bfe42ff2333d19ec0cde44af85ee820021248094684260a9b3c3d1f4ca1ba50dd48dd6437621a080d080686034401a040d4a0d6f06cf81bb40d4806b6036681b700daa06e2069b82ff90bfc85ec05f30fdd47edc8750076f01e840f5407995fb38f4e8219088f9089a1b3f022701ec40ea2b5c27eca075207b781dc00f6407ae43db216880b34fd0a7df63f0d7eb905a602d282d7826a219404c2422358c8c410050c00bf5242c90164c1d7e077d03f903df97e843f7a7e94077203aa01f080f8807c045c78178dbacc19a97e828ce703b503c3c0ff8a3e102d10178d1f54fcd0792c3f181f9ba12b10cd48bd707fb22e3c0b34d98e0bc62f6045c7b91684d7813647e6007567dcb040142562fc607e488454022b01d8d0bc60b8f02d10166844c27e2a0958866a56590f139315698aa05eb817200b3405ba4236071e423b410050958847d047f01e010bc605a202cd081b8fc5419a519ec337a0958875c03bd01f8c1fae097707c7a1ef5596418aa07e7217200b3405a202360178c08ec90783f15058d02b181584157e3ef55f4f87bd9f52010050c00beb71f75a16480b280f7e47ef21721b31cfb80792c3ed803b901f087dc41f021dce07cc07cb2178c4864be3e0cd48ce703b503c3c0ff8a3e102e40178d84942ffd792c3ec11f62218047da207d67d95095745ffa17b9311204c2064b218542a2c1dd40fa88b8f1202016680bc680b2303e8669433e115185ffa19a519bc867c0bed8c9682002255d08f408f602510ed682002255d17fe8669456701d681dde0f9f43ec21e390a9c8a9e42490103909f08483030081501338c129212ae8669467b09c59096417d21f9c859a02e4022f80b4405e369b504ac45ffa19a9199e8668432e019587ce8856902b501e840fc60fd703d923e3d0f7a844e1f41a1584157e07d057a687d985ffaf8c00fa08caf0305232f80fb284fa02a921c910e4a8de7037a81c4c0e74eff6080286005f2ca26f8137e04e003a803b780f5407994797a3cd9089c3e5e050f21c4d0e288de7037a8e2051c6e05714ecd0bff42b082afc0f38af4d0f3d0401425622ffd7c4e8414023e011f408fc08fe03bc83c3c0ee087724773a60c87c8a8561055f81dd55e9a3bba17fe86695f1801dd5195e060a432e832f819bc8eee4376a15e40bc6068202a9a1b4c0e488bfe46f3817b00e66174e434a89d60390a1c891bce06f5039c81c50229a5b0a12ae86695ed481ec40ea20edf03da01ee40ea40f6f03d723d797c1c8432111f2b9b50cf40cde4376a1bc10d040688034c01b4c4b8081ae17fe86005ede01ec10af23dbe1ee003d7d7956060a43088f7a0171e046c1efb05c802ab6870146f381c740e72061044ff81910298418010e12870a470b21bd41bdc06f80399039d80e5c061042db0168c0c882dfe0802859a02e4022f87bb29720438421c291bce0dee06fb81c040dec04764234bdc88200a18012abeb4ef0380a1c091bce06f506f301c740e480739037e0184113fe05555ee301059123ce7b20802860042348217c0a608c4e0b650bff5ecb86699edb02af87afc2ffd0cd2865e065f018290c26f30217fe86694657818290cba0621065f033790f6086ed42b001a085d181e2a17febd7d476703f3c0fe40fff03e121f31089c3d9b42b082afc0facaf4d0fbd0bff4334af6380fac8caf0305219740c420cde4376a1a081b6e06e022a3040144eb02b7c79ea8579027d028790e26871446f381bd41bcc07240391015550a92891e50a9060043352f5690caa076a03e221f39089c3d6907d7a158413ac0adf054721c850e448de7037a81c200e04b65617fe8caf0305232f81f7e8abf02bc813e80aa487244392a379c0dea07010384ad958200a2ffd0c0086695e90a16480b2a0ebf03f083df90f92983d1e9d01f49195e060a432e832f819bc8fb64376a2afc0af204fa02f181a0832d286d306f382ff90e6605ec0ba3056104eb02b7c7a5a155b4b9021c210e148de706f701c4c0e420e3f7a490701438121c0d1bce06f506f7038f80e44071505472287909f414f679003c961e520113878863d011e8781ee90bc60b8f19c7245350e72873c46f381be80e0206f96e950bff5e8403dd9195e060a465f0f0907bbc556d4272902e431b018d40a184e925858f2820a7c3ce743ad01ef11f1c89d6056f8f040205c3cf55e5da18d9c97410050c00a255050f265010c5209f608a6a40480e72841646f3824780e42406a17febcab0305218440c263cd25e6ba15e479b63cc342768e230825c275815be3c1008173cbb825621ee913ac102e05c7af1d83002f3180f7489d6056f88954205c0a1e4b61218a420240b8f66493cc207bba2758205c556e0cd2865e066f21bb50d04f11a0bc6243247090579027d028790e268714438aa379c0dea0dee06f301c740e720e3703a20393c53302c7a17fe8601032e819a50cb28cde4d1e06e582b082afc793a844e79350bff47cfabd343ec42ffd0f8aaf4d0f8d05e30aadace3922a01c06080284ac42298115008aa075443ab2113808e8870143812379c0dea071d039c838dc229a19054587816280a5a8a17147f0401425622ffd0cd28589058b81634789a8453022a011541d6e075443ab2113878b43c60429f032bc0c14865d065f033790eb286ed427d01a0832d286e006f3832591c6ca136431c8eaf48a6a27580e729b7d147f0bff463f8188414be860a438f232bc0dea218e439d114d83de2113859645c82089c3c432e410cde433d033d8192c96c90bfd06d303700622464b41c210e14acb206f3837b859581eea179c076603c181ea40fd007f103ff01f051edc90fb422701b550d0c0dd60667a19a178542cb20b903c2585ffa1584157e07d557a687dd9e0807fa82bc813e8711865a60bca089e1e070c55cc9741a08195c6e4e1b5e8db6434101a201a1eafde0800841904178a368c14040082f28cf48ca0c90c909d4275850f4cf49229a93de32950bff4334a1b4d0daa86820343036bc0dda06f106eb019a1195c2d6e773905a10b55114d325d0bff5df62160c0c9a864e54370c4e1423ab1324341031d80d8806e9101ba18840c44ef22778c05fe50b501b4d0da886d5434101a100d0c06ed036e03759ddc419a519bc8cf6033e019350b060ccf56b701ba517fc86826fe9066956b70337917fc9bc6437721a080d0806c4037481b0c0cd085a1595d05aa45cb06659de20b5b85ff42ffd0cd285ed0bdf21a080d8806e903342333d195c0b96067b3b9a8334ab5510cd08cae17540cde8200a1801163e059202c9816500b2a075e077b81e880fea3b8a1dbfa14c40a640533029a01f251efc87b442b1813680bc8ee620c14a82219bd1b77431205aa87ef222f80cd4b79e45c70eced0e0287025ace219141bce06f503a40397dd9ec170c0b880fde43f6a179409b43b4a42d8a163047be845e69b505e41db6a13480b081706434e21a791a7e8682034301a20688286e0036c81bc00c6405e00b7d1bb69daf218b00c66063203da21fb50ac605b34394239591bce06f803840383c3294ece21fbcbb5b026d3b5682ab0158c62c2b6fe02f03b109da9a178076941fb67298b27042ac85de01f6c85fe424d02f986c9812aa09589f8a42e301ca51cacb4d7437a81be01cbe0e0f04ab26094131c16ea0cea85f10b75046c05c70e0c1c4c443dc256410050c00841645a7811a809322ef04c80818a59e6c10c8089c22441dbf053a026d0cf49c01412b11d2e04b91a2c36e2826d014e4095885a205c78ce394fd4b5db025c024bc11ae33da4587b82783c8a1d341dac0ed703c481e4068b0de3e12aeb9f442ae8e9a475fe3b0944af3a0184abaec11509684ae754304d86e873a831a2c0ea796dc484c0740306695d66019390c9a867c1d6a8eb84750634581d4f2db8909800bff4334a337973c497be4377218040c260615034101a101a9c06e906df81ba0723e98b344f3864385ffa19a518ec0cde5a24a1bb50c42062303410ce400dca06e9360f040044aba100c101c04b11153a1a080d12044044f90400437021b890dc686820343034381b3e0d16035401af8754a889f074b03a781d6c075e03b28100c101c074c43b121d81088004da02cd011343f4c050a450b21d4d09c604e5075726b610ac404f51bf5229bc3aac255d752e84b0025697be9a2c013006dc4079143a683b5c1e3c079403c481e41c8dc19a50be8867e02c322b5c74f23a830bdf2d160098036e203c923c590f22874d076b83c780f28059a029ca3f4823c83a5c0eda0778077b81e081dfe877e476b29d303b8c15b80ad817be43ba211e41d2e076d077b81e181dfe877e476b2158809b40b8f0226ac8c82002255d17fe86695d04ae84873ee8479047b023dc1d2e076d03bc03bdc0f0404040257012c01dfe877e476b21668744486e04370a1b890dc686e4434101a100d0c0d0e034401a381aac0d6f06cf81a341aec06e60354037580d7c069402fa219f819ec05a202e301619153c066643bb2158009343a2842b601dd10cb28917061709b40142c994a02191b92822d0144c15bcb14946578594da24c1935742622a7434101a30449286d0436921a101a1c06d8037701a40508e16fa740122a80d23095742588e4c90d228694434101a201b3e06e4482709575d0222578726497c073ff09575cfba12b83174e7fe08b4c52617fe86694327219353178a84b03410e7adcf14a179371e331b2f75077003da03cbc0ea40751076f81ed511bee4d613be108a0dda0613066f219a50cfa067a0fbe25b2c33345ff9ceec31dd4ea4a00c436e21901b234100112aeb3130c0688145509684ad02620130c0b0c8471421201039083239c5437021b850d04068406ab0607d0d5c0aef028a215a8326a5c584ddeb149437721a1068f419a50c580633088f2317c0cc80f6f03b801ec80f680f2f03a901d441edc0edf03daa36bd0db286820343035dc0d9806d306db81b800d3c0dde066f2e6790bdc84c002d1088f91cec255d0cd285fd433f02f9c0cf8058644b7a19310adc31de0b94396e4316018cc223c863207b781dc00f6407b4079781d480ea20f6e076f81b650f6a8686034f037785e9e87b642ab015780ab20ab703c5284b80f608f5f424d0869d122e0e56536801be032940e0f095139491ca6216000abc055d055b81d441dbe078a594ba5f6017fc85fe509621a081b5e06ed0b7d21b850dc48684034301ab80dcc0dd604aba2ffd0cd28cde578e233d8098606655bee065985ffa81f5474219a617fe90fb47b721b4d0da886d5436b215740d0406840343034381b5e06e606eb01b8c0cd0864e4326a184c89cc88f9bc7c19395186193608008957422801144238c255d0cd28ace056783bbdc91c35dd1afc86820344036b8de3447d034e4257c0964066c151587b182aea36f8299814d03d7417951734a18d0bbade1a0c008629062785558200a12b1229a8739473b21cf11bce0dee037d01c040e1406f90477a11e108d408d72911040149be860082f30c42412acaf5848a80705964607b6820022ffd0aba058646bba1af10d7a86be434101a100d0c0d0e03408357c1b5e06ae035401b8c71ca060a4320813d40a1499c10b690a578272831d80a108c9742928a3785ffa1904149e0a4e030521394146e95820a110cde43052190818ec325e12ae866942ba0279c712a38bc434101a041abe06b206b781bb470e88a761c3921aa10d0c06bd02c3215b812de8cde42648190852bc35381aee06e01c4b050882e20e180595a9bb866370d1e03510ca58266c387c1c6cb29e5cd88a5f4322050382ba994784cb382982072120c2524619c340c10010cd2850a450b2128d0d308682034081a840dda0cde42bc01619099a994933bf0b8e2abd3893708938840b0d09e770ff0728434f04ac471b29d611bce08d732e10a6f1c40a4e84aadc35390d528682068701a040d380d3658b104e5028c85c3864bc12b10e1050820d38869d434f21a080d08068606a701ae00d0a06b3053b38728359035bd654410010a1499c102a6a6f94084ad2e61aee86bc435ea1a080d0806860340835580d6406ae035b01aa1c2ac17107092c45a0958866a438401d20401e25fe0958870803920db184bfc100109c605084cd002859081c841804178dfc5146c8a7744f3851482e206035656c10c8089a2c9c0f4b08be147f046c44fb048012df04ac445f086990e02935f46f3812e08c6c15d013ce5b8e0a74cd3a095499f512ad16d742ae0b6111b6c96392f8b365016ff06495cdb07f842e22695964e87ca9a6eb64f9bb038109c092ae4dc10c12b111de870146f381c203ff0897e0d9c06d544270400434a81a601aee06e90251a12890b0c84180487229fc36ee8c5f0cd106cc0369a21384bfa117817be047544c7a11a8091a105a0bc6e0160d0406cc03699c1f83198be843d9c179458a233444d06a16980b4a07054707a658c1bce06f8038881c580a0814460b52b0da0bda5efa09ac62560b905de609c6150209588b8e08992d6710970045e6e7937d84e93a3ad80ef00f3f03f105c190d3c97034343018b00db237ce0ccd87e5863b030b828f42ffd0c2c16666fac87e23ce537d3479f9d2791fb04019be1a18b06f96b7ce031907e58200a8b950b90d92a341aa3840707237b80e06063303190d18c3dac19a9301a17781bde8def10ce8749e1d6c749e0958866a45c70de850ad407781bc4ab2b46f641eca0ae8651e43468ab702ac81f410fb28917024d0255941aa8516080284ac422f0117012fe841642bd011a0268c40e936a468366f3a1006171c556a663e8716437c0383dbc9410050e72873c46f381be80e0a06f904ab212a9122c6672095885a91bc48de1912ec36b70f2904ac425d0dadc78f4dd500f2c377e4b9021c211bce072811f987929bab8dde81e2c85396ead331303c9217206edab6fe589c82adc0ab2078a43c621e354808053a5189375903c5215746eac8a6f078ba5c590dc086821b99215b80b0c8aef303f04014256212e011ae05f6112fa8e6023ac90117d0cbc58200416300f2485c86ae304ac426d0da79097004c01ba18dd1c171e37491b8f87c0829cb324829c81175b9e416300ac631785886ac5584aba5de02e06096f59898dbc86e10dcd208f0870346f70383812ac84aa424cb11e822f18a49b8cadc7db9745c590dc086820bdf18ba87ef01224621209565b93a14e86e488b9a6e428505181a22e3c0b443400683707b65a9f2f8f822f0122417be1b5644ab22c58c5841fb4091209564382a1c191c1c8de7037a837b80e10070c038181fd908bc0bdf04c7a2c58c51c15580b18058a02b1815880ac036fe1b7e03edd6dfa1f4e177ca18e0ad864fa6dea85c8022f011e10e04848905efa14683db21f7169361f520f4ab6d10244825590e0c8e0e437a837b80e18070307a72172008bc0bdf023c22c584c7c18016d6e8750076f01e840f54060d060f01e9509b40f4e42e40db246da622a90f3336d11a6ba2e582ab0158c0ac405600797a1e710f3cb139693705ca02cd36c58537955b849705519b5ca15580ac6056202b00d4e51e5e879c43cf222f8400eb4910f3305a21a6b85b18200a12b16d3c841202298115008ac076a03b0a1368171e04754380a1c0d1bce0dee039881ce40e5422e64300216880b628b7f430d118e8200a12b16d068414023e011f411fc0f0f077f21368129e870543832383d1bce06f5037c01ce40e680e5603a001e010b90059a1172a1751229a7f8e0958866a5b1fa17a40bd40bd605eb81fc80ce20fef426d03fd90b90365e0300232380b3431fe448b0d98c6cce8de70394039780e8605b542dca186063f410051bcc07360bc88416829c8557d117c07024c7305ba82ab0158c0ac4056018b0a3dbd0fac87de45df0801d0c74349102cd071fc3e144e84398c1005405e17e10b6907054c788bb6884e84220bf0c1260125ca07e2482193608028de60398972e848b016743fc617520958866a5ae8a15a00ad2056a03f183f5c0ce40ce603f2a13686bc80b8f0200210056c1004aa4382a1c191c1e8de7037a81be01bcc07390391039586c22881e04170d7c90a74053903d921ef550bca7601a5ca10980aba33900284224580fa084e20a8d04014300210590b4c05b142da218680c2086294f310499024d01f656be4853a029c829bc0f6487bd47c7a2abc4ec009e702ba05bb82e2c850842c321b8109ca0a2f034128f282d1010056bd28de706f301059122c059d0dc88956864702fbc1c9c074903400b1e82ab016300ac6056202b001ec90fa087d9589cb5d9845b81675a6d43f39400e85c802cd0d2440f7a88be02d134da8200a12b10c0084da1adca16480b26059503f6a2e3c0b62872843952d35d1bce0dee02c601c200e6c07030477a25fd09a0092f176d34aa5abd01fe40fec8b8e03fb2d6146b3835954256220b808b80478423aa14e80a7207b547bfaa17911ae097f43842379c0e0a04aa50c2012680fa69b85680904ac4380a1c0d1bce0dee038403838c0d410050958b393025521c151c1c8de706f7037980e100703020b225fd211a846802c4275982ab0158c0ac4056003daa1f4d1f6eb1391003ad2444040c5e26a78353e42e40d5486726355e19e90d5c10b18059a6125040142562180169ae04aa4382a379c1bcc06fd03840105912fe85a60234016c50862861a0314954b8300219a90ca60654060b818380f72b53542b1814e80b4c341c20ed0600422e02cdc6a908c17030701ee56a72053a048b1b5683002cf486a7e34d702d8a16942a968c360f5d1a0d82c6309283fe0cf483db4141450bc85a26a5b058c1a55a11e1327639fe0802b393020b237991bce0705039f0d2ac25541005095886005a8b2155869ae34b642e4016c50c340b3719c9812a90e0a8de706f301bf40e10041644bfa11a0086286296849040142562180169a034e819c98d4100954870546f3837980dfa0708020b225fd08d004314314b45782c602c3c0ac4056005c78d3f52fa260620c0087d443ee2c4e4400eb49103e02d3bc0b62861a0aa5acecd4f9e88d76775072843952379c1bdc0de6038401c0d992420b869b2858c02b10d3740fa8b40403e021674116e0b8f69b505c8059b81170620a11e269ae059d4ee104ac4394239591bce06f803840383cc0d410010c008c17030701ff10b903424441702cdc697285b15416010981cac8e5743e221be00df43390070781d041f5eb4ab43090400420724c74220410050b440b8f19e8a379c0e0a07280255225590b62842167270c8e688534a543fca1ff14708b10a45cb348842ab016300ac6056202b00d269470807b6589cb0449a48a00783daa1f4d1f6eb13903fb2c40d400eb4910faa0f7f85fface4118ec09ee0dbba182968920576101c86d992d481005095887f64d06a1c150e0c8e0e46f381bd41bdc0de6038401bf00e06097f44978d1a94ec0180d1a3181ed50aba3468020b2108c08d033bd44f302d3d77843dfd0a7279d60800882e048b01170167cd18a0a7444ca081c8422427119a08200a1c151c1e8de7037c037981cac63966754c502080284ac46f301c200e1a073607478105912fe85f60cf9217710af8057a0cc30bff4334a182936eea6971b5f04cd45f3988d82b18c6f8200a18010b24059302ca016540efa07f5030601fb5171e05b1439421ca51cac8de7037a81be047d6873407470383c091205d244ab217510be00562196f0de66751060043352323818de954b439f2194c0ca80de74f2504014300232380e0a8e0e46f3837b81bcc06fd039601cc40e8a0703020b216d80932046a0218a5cb116fc88ef4314817d51b1c1001301a24e8672133cf0c010b8f02d101674372486004647016300b1433e046f381cb00e6205b611f5a22d8121e0478438121c0d0dea0dee038601ca81cfe098f42d8a17b00c3405fd4637a2f98189c16fa080287010394011e1107e16c608481336080286004838810590932046a0b34218a4b364158d2c941cb00b6c8fae186c061a084504014256232381bcc0708038681cb00e620745020b225fd0b6c0b4f0235017d8485e67ca0800a7600c0695678300217d833e48e1e46f7037f81cdece5608028416540fa1bd111ae05f631fd040146f30c4e99d1410c850bc8602080284ac420b21264129e84893ff304014256218011bcc06fd038401cd80e72041644bfa184108da05f60218a31582ee412657f6c11b8218c22dd410c9d8009c6142208028b8f5fcd090f12ad0b8f5eb104014256219a917de077a03f183f5c09740672067303c7909b40b8f17ac21ca10e52872a472b2379c0dea0dee037c037980e58073103a281c000e680738074701c0c1c1e05b602f90cd810b18053904ab22458082c8462023504758200a1801191c202f0aad810590b3a1092084ea1759129e85d242b101764196e85d8060b019182df45b090e268715438b2379c1bdc06f8038401c0c1c1e41aa666a194a0d02868350e0a87064707a379c0dea06f806f301c400e2c0e56198fb32b838421c2931be0de706f70387c0e260728037b039d80a24851142d9a95100b38059d09e505e2627b04ac423c28fc4c2ec1ce41c5c0401430021445475e144a0d028685434101a181aee06e0034f03779127435dd2eec1afa320a863e652e3c5a661687a2189e8ca5c3c84cc1d1d3e313d194b874d829c8cae4657c32e643088c4f59804556c7cb43c780f28079603c92cb910a0a32f24219088f56278212c4341036bc0ddacb2e0c00a86358b2015640aac078c43c6a27584858248e0308213f450f4cb8c627a31030f15050519702c4f478f42ffd396a0bfe42ff2ca8c654486e04341035581b5e06ed0de8a144c0c14855602bf0cb39627a1e5265948432189e8a2bd11ecc4f462c8055903c921e310f1aa48e04eb0287913cc04fa08bf8f1785ffa18100f109cb502af1bc8820022ffd127c329744db813701e7e07a8030201e996534329c4282886e809b408be0e5a81790632889170de422adc79bc816c0c9c864d5006219a50cf81cb50bfd0f2e42ae850882ab0158c0a103cba0bc8c9c208008424119d040146f301c74082c89f60a6104014256211f008fa078043b923b9d09b4053910d326d484a7417983fcc180115be09d6048b8bae50a468e36471ba1c711bce06f506f7037980e0c0714039182879519a06292035040142562c91464628453022a811580ec6875458b08c9890864285e022607529926a14e050c6b16402ac83abd0eb28adf048b82758147e8e37438e21bd41bdc0706038a01c8c09528a1e42a8054683a929b7d6228076142cd013680a7205c8640f04014256211f008fa047e03b92c584646804a9438321bd40e4432371881877098b201dd515be81c60864285e0226077099108c8510f848ff658b08c8a10864285e02260f6f826d014e4117c316403eb2245c171c6d52642e3161190e8c40c3d94136862c807d0448b825593278bc9a0864285e022607b28200a180163f0859202ca03f791efcb1fc429c0113009b408be05c7011e10e0486f5072f82dd90b74863a02f6061fc327425594d60174a0f68a6df588a0a1143f6c10050c00b1c644df026fc09c007ad07a721e65639231610256213680a7208be18eba28790e268714438aa1c591bce06f506f701be00e100e3703818383c31a28a3f425521338e99c3cbd4dbeb1ce188a080c10f4a855a0dab2245c3ce4816c622c064e43d2a18e8fda410c850bc044c1e5f316418be8c6010ac6053a636d04014382a1c191bce06f506f301c601c6e0416428b0118051fc1368261031b103e0270087bb41005633807d4448b82b7c13ac0956450f2a18d0ab20705438321f711bce06f50828813e81bcc0718071b81458a43422f8632889171431a15641f3c8b8e18bf283e8200a12b112ac87054383238391bce06f506f7037980e1006fc038601c0c4da2047444bfa11a0082c89d74ee5310318b0b175846b9b2282190a178089807b6426d310287bfa1f0109b4c436080284ac43d721ed9171c04da029c840e94fde1071038121c0d0dea0dee0386038384da2926a156ea18e0fa8a4a840a5055650c706914349a1a510d040d0e034401bb40dac06e44d4b0713438b2379c0df00de603840383d360c1a391a3c8682034201b4c0dc006ee4d4b04004238a23990848233e155c29de0dc086e343410343902ac10c850bc88f60cf819360abca18e0bbc206662650b4f082d0bbe62070bfe4c3f81b4d0c9c864d4341211d85ffa17f917fc85ed1433a5ef90d0406c406db81b800c9c864d463ba81750c0206140377216a90d0806c3498504014256211e120e20701420b2379c121e65c250bc85de1656a1a050d0aae88434101a180da684be0b90c42e508e19360b34c41e0b180e564bfc305f984921630fc641c0d20ee16c60abaa18e0864044d10c9237990dec8de706f701c141c2e070a187b288f142f412b10f5ca180511e09b4412fe892f187681781431c155809508917055b8f5f82690134c09a805840b8321a710d3c8d3f434101a180d100d4e037001ba40d0a06d903780c23d0c58064d432725be818fe28471864210c860ce07b643d723d79171c08be16c9a192985c81ed91f2cb0674537811b037ca07f64aada1c051bce072c0398816d80b4461720958860046470c2680b94309d03d723d79171c08be029c89fbc08d82c9d4380a1c090e068de7037a837b80e3a070c073f89b4412fe8af70298218a431c4c1900ff2201a1eff05c8184825e384e9c201a03dd2166814de05a2162c85b1942307ae983c01ed960fe843202268864943700de64326a5be81bce284703d721c041ebc8539434d111e0b7d01eb90a7223c003daa1780ddb45b5c0c9a864e4b7d0a11c60ce84320df28172860d4b06307bfa1fe43ea86eae0fec87c0429cb05e85ffa28593b885d5e37ca7ec60b341fa5182f229bc3dd485704ab410050958860057cb8bce05fba304442c90164c0b2a0fde42d9a17200e50872a46f3837b80e100736038185c8008f088ef422f0bce84bfc6dd4b6bc8e100ec40ff703f701e980f6c87e6077f81fe80a68302c181a2170c5fd084d911efaf589817818cc0aba28635619a7838269013544a441e4a0aac058d17f40c0792e0c8d3f4344063fc0de0186f4b818a11c0f80acc91f2d2fec03c9215880ac018ff03ea21f7150bca007580421a080958a2e645c781ca147be8de7025c013004f4e17be142587c086a701ad41aee06d306db81b800dd22e1e4fa527ba41bbc868603428bfd818ee9b774271827b82844100117fe8caf030a8199933400508420722a5d625424bd40fcbf7d0d0c06d50c7faf208200a170c5eb0a02f039421ca947be8de706f72d58834281b6579a410050958866a423c811f008fa08fe074b01db80ef2077c03c183c380ee08780429a0166845ca87284394a39591bce06f5037c01d200e680e0f1195a175117bc0656033aa19e45f64855602c68253c1daeafb4031981788334419a531161ba608009927426a815700c6605e2033421ba51bae86ec4341034380d1006810354834dc2f8a97160a0a053a17cb8be3d0802860044df026fc1e9caf32143f040142562114c08a8076342e408b9520f011da080284ac579c0bd810828047c023e823f80820078042cd08b950e50872943952395d1bce06f506f701be80e220736039c81cd01d1c0703071708cad0ba88bde17b3a18010b1a0abf02b08556c196e8c16030e0141050fc18010a248511430e0184118ac05a3176f040157a603f78171e2f58439421ca95ab88f7e0802860042daa16d10b3a059c02d1816909a6c158d619c19a55dd0337a195e4d4a080284ac4300217204708a2e542c9816540e50872a46f3837b80e100736038185c8011dea17a4268013385db41801183e0f0f11c207fc8b6baf1e8bdb85ba8c9c22e582f1044790c5a0c5f02ff21b6536ee8686034f2eec82f0aeed82eea8bc8256219a90ad0056a03dea81c43e8417880abc81fa2f8aa17a40429e6a5e2e05ee42ff21b350d081b5237165efa0848119a12ae8bff4334a12b45e068682036981b800bfc971644cb82f9c19bc9b774377218800d0806b014af0bff4334a36bc0dda06f10bdf0182919bc85fe50b21778823284718334a1b4d0dac8682068701bb40dc62ebb19bd040146f301bf4cd0cbba9676c255d17ceb99a3336963a48ef0957488f218b418be2c471616a16a820022ffd081a09b7026e013781d3e0f570202810200c082eac1755abb4c0a74bb320aac0abf02b081e751e6e998742b6998b8334a33790abc0669446f818c80f48844116e3211380cf4067d0321015380f34aeb00f3b0aef0a5305320321064d90cfa38d91c6e8de7037a837980e72071410d423b385c7811b0522021395c85062c02af0333d4e2c8669433d01935192c853318ef13a4143d06005221811b0491c0b8e023b21c051bce071d174901e750af204fa050f214c1186c463a12ae86694cc3a1539095a0cf60be90db7037001ba42fbe325a17fe86814341a1a080d0806c406db81b800d860c96463ba18040c2824c20b55064d437021b8d30fe8682068701b580bfc855e37a3040045ffa16400b2216aa0abcb9960de886f6437a837b80e3c0719518b25bd12df2c9a16a88b5c05b442e5f03f62d94972e226d80f46b64a5c82862c0326a14c40a6405341726a3a7c0edc0f3f03d101ea01eae2da85722079a96c922c7c1d7c077c03f101fc01fce07b343e42aa345b3645362e4023be08008bff446f8b7d5163e0609075f01df00fc407f007f3810240c060606170f01ecd089c2e2e02d12e1a84aba1b4d0daa8682034301a700d3404a3571081f690922096f42d12e1c855f88b900bc68b9a0a6806330c9b04c002f1a39d84aba19a517fc85fe56fd012910946a85f44cb01a710d3a99ec434101a1019ec067e06bb81b941a5e06a6035c0333d199c84954319817300cb28a7f053f016190a9c853209f1069843410178c473a84c02f7d040045ffab7180bfcad92426e013781d3e076e079f81e880f500f5702040b6a1171e053a02270b760094686984341016880d380d6f16e80661c5b668abf0f3b095744cb0255d0b442dd004b7a1a755b9ab122098023df0b9787a68334a1a7533d88684067b019f80d70153a0da68682034e035bc5b248e9f03b703cfc0f4407a807ab8b6a10a0a044e05c7816885b668abf11e8adae82f188e750b6884c011720661c3cec10050b6885b542d3197285778586820022ffd136e04dc0797214d0507c35390d5086a9434101a181a1c069c59a30739473b2379c1bdc0701038505c80aadc1e916c94448164ec2ffd0cd2ad824369a1a081b5e06ed088f0b551192c86684309818290cba337a5aa6ad6542d5095742ff2b5f9095ab4520cd2ad76142fa1a610d040daf0c0fa33d96aa419a50d3c99ec4343033d80db2b5520dd2999e599f06694369a1b550d04068603768375819bc8cf6199f053416a9a5dfc1b5e86d9434101a180d30069e50bf04d906f3837b8405e0de6038181059116c11e2223c333e0a6816d750bd0400569821a710d3a869e434101a100d0c069806bf81b100da606c30342812910946ad0605ff2b4e459da05ad42d62107410ac103a08008bff4202810200c080c0e02d082d59172e166608008bff4334ab33c59aa2d061686a10140810060406070b44d0c640ccf42d6a33d85a3a22b550bf053459370698434ca1a690d040684034301b000daa17f70b3328204b8105fe4369a1a080d84063248fd053a49270bff56810b3b40bfc85ad464b2185167c4100117fe859002c88b5685ffab3b40b5a864d464b214cc0c282cf8142fa72cc34cc10010da886d5524281a100d0c06c0034d01291083a166659d686300317220c85ffa19a50b5a85ac43110b37d0cf8064346df21a080d3006d350bf040045ffa17f942d41b744369a182910ac0682059796748363236390d0c0d0e036a834d9648c37590dd88686034401b541a6eb24608028b8f0aada80b1405e070142ce97e08200a84e431be19404389a379c1bcc1b86020b211a413ec04744c8084d25147c4636099025be0e1498df46f7039d88a6c2e582d546f9564e41c4c0dec0e7608a69979853b054d8dc4222f8434c08d7028b0a07d2d86857113b3218f0278c29bd3b3c17100c68a17a0dc086e24371a1a080d0c0d0e034e01a680dac285f0bfd247750bf06340df2a5eb847f84a48300216680bcc091704ab21c150e0c8e0f46f381bd40df00de6039c81c881cac07400c7ca16c53fc606280aa5a30d82a4c90c80ac2051152a2051286f32910437b410050c009720426c81c210e148e1651ef8379c1bdc06f80380838d80dec071a023b211a830f08416427802cdc0c2085a30b651d260e5517c540d109574256a60e85c7a81d8200213a5338c6e8608029951161f956185ffa3f7c21f696cf0c1504180a870a770a870684464d0bff4334a18290db2868606ef08c3466f413085ff412681c1e86f8038b014450a2484fc027e8a86020b418c83f643cb9089c876e09b4948a3388100212ae8540426106ddd17ce25be12ae866944b7015940acc0ace056781d681d6e0eef079f01f800fd2095f0259019b01f3e8ab715ec0b04d0c64063303f221ec5089ca8ae57c42be855cc01e3957da04da160501f91089aafa617fe85e015b80afd437ca25eb434301b880c9aabf74341036bc0c14862103110333d0b588dd746870d8e86a701b112f4c2ffd0d028d0f434101a200dc006e906db14d782e201f91089a04da02f3252283d8aa8ad57c685c4022707e495aa21dc8299014d01f1c87b142bc813e85456843210ee2178954d418010c582ba015c3a27980c522bcd4299014d01f1c84fa0f632b3915aa01e39577c07b1427d03e395784914d439ca653c73b41f910bc02a1242692b6f8200a12b10c008c8e02828552d186c061a026d056300c70873e473f239fd1bce06f506f7037980e100711039c81bf00e061578020b2140922ca1b94446b043d02114171054a407e443d8a14d05730078e4226ab8f826a8178832688d77435ea1a080d0c06810be2a5c8826d044bd0e02870346f3837b81bcc070856830bff5592a16240af20f8e42990ace456a8078e55b101f910bc02b6f55a90594c56e0060a49bda36d909e8068808a52343cdf2c2738994c1ec528faaa79426b064d154248d77435ea1a080d0c068103630a3412f3c16a456aa07b148a6a1ce51cec873c46f3837b80df40705038501be553d4ad495a9c13554a8c24f95a7413583268a85e4dc00d778ca88acf51bce0708071f01c900a782b4002aa212605678870346f70383953d41801189e05e52d7b07052ac30401420b245953c2410c85664aa8d03d8aa17909aa044d0f1d07e442f00aaa00f1ca1dc03002323843248de646f381cf80c708c160c73060046470aa9c0f628534158a210c850bc84d503c7211344324aab246f3230581bce073e0c710600556b216a456061934542f235dd0d0406810bdd05f140f1c84da157d21794189e167c2d47060042690135409ac078e557d2313c55da85dd2d7b196946f381c1455de2a7a4384a1c290dea0dee0392838fccb3c1bd132da37be17fe8600432e0313c199e954b4374a37590c2206820343036bc0dc4060a4326a31fc2aba86410380a3e391bce046c038e85308200a12b10c008c8e03f2217805550078e55562134855648c16061b018680c70873e473f21d011bce06f5037c037980e100e3e039201bf01c1e053c0aa621545125c04980253025fd082c88b6084506004647018e52a96873e4627999d8c9a2a1791aee99ce37cb04d552a10505154f8a938547c2a8b42690652852a21e3a08642a8d03f22178043b884d510d421bd11bde86f5037c01c940e40053c02a9215450cb8091f4339114d49a5996695270a8f854ca0a1e42710a9e5229a8739439e2379c0df40705037c8a9e80f1c84d502f1294c82f3249683f2251f50bc004d60a8784ca432688d77435e21af50d7c8682034201a181a1c0daf0373037580dc611390c9b0600464701c4d1c5e8de706fb038f80e4807390cb4a1d080a78114d06278154518dc86110a72012683c74170c0b8807e6520207e48299014cc0a6a0f8e43de215e409f42a3e0b90051f50c6c114d431a81ce527480de722a50600464701c210e12870a46f381bd41bdc0713039f01c941c7e0e76050f214f0229a0c3602a92313c6374a440538207e442e20a7f113cc04fc027d03e390a642a1d03c7213540bc2a5423294147d426b0a81c54243e7e0802860044ef010800c209182129d05e0031902adc32688d77435ea1a080d0c28f246eb032bc33441005428a28d64389a379c1bcc041642f00a5400f1c848a53d705114389a1c591bce06f806f30383c2e40147d426b014d453d485e014a801e3909340917129d049a129d0f9f54e701e39492c85dd055b818c832688d77435e21af50d7c8d7e434101a100d0c0d0e034401a040d9a0dd60349836b8492a066845ff223990cb081b60bc2043e055b064d11aee86bd435f21a080d0c0d0e034081a680d26921e5258078e426a85c80525429424389a1c510e2a8de7037a837b81bcc070d038e838f80e48073903a401bf01c6e0722039e81d100e060e4f14a8a14c80a66058307c721ef10af204fa109d0178852e48adf04eb02c79531406004335232380c20a97a4200a1801116e045d14bc0105944b684690315132f8200a12b10cd4859c065b018750a928676048f012380cea841644bfa33fc08d2093609a30523433b063e8200a12b1116e045d020b224d84bfc10010802853c0cb4a15450cb8091f14b18333d0dd286ec434101a200d020d3752b504004200a44791b5e8db6434101a200d300d0f0251a128911fe041802072108c082c89d7045b96ca82f10a5310abc111e4b6c193485ffa1578326894e4435ea1af90d0c0d0e06eb01b8c910c1449325c0511546b013881f1c89e6027e013f41f3e853209a882ad8326887bc46bba1af10d040684147921ab818ec28de3294292642e281f99491c29060a23291f4299014cc1f1c87bc4c97217948894a45d1bcc8de703898144551ac0f9f5488a905948aa972438b414452ed60f9f5477a1359483410050c00870843852379c1bdc0713037b039d8450c144a13cc619a0c00a8ef46f321be51bce06fa038981cf0325c051147c72279809fa061043088a3c90d040d77055b993485ffa36bc2906460217fe8ab70c9a235dd0d7886be434101a101a1c0daf035b01b8c223c064d42f2892591c1e86f8038b01449325c04e207c7215050c8246420c0085124288a5dad09dc04fd26992477124a8650c3c74100513ac0a1e427e0105909141b9742a8094e828a852d8227249385ffa29b80a700f8e43de2190418ec182a0bc8288b5171095742608ade944f884b10d040daf03768a2bc50c6855e02f1a11e85ffa19a54d8c86e1437121b8d0d080686068701b980d8c0dd6036b016b50bfca876378d26ae14338a18d0aac20e802ac82adc0abc079603c803c780e9a078d43c621e290f12079403c8a1e49447aa1c621f686d3436a21b550dac8682034201a181a1c0daf0373037580dc6064d42e5287b82af0ccf82f183fb94d4844e60abc19a20bca847a156e0cde467b019950c2c19660a74244308a6a4938369a1b590d040d0e037181935423a193a17fea06602ff28400bdf419a540fc97d811d01bb690d1095784aba19a54dbea85844b703cf936a49c444d90276302aea835824e84168382a1c191bce06f5071f01c88c97c18e829141bd437a462e82e2262f2434ca74b14bf17c20cd3059a3f4b04014300216480b26283f1efd048e2d9d282c1fbd0b8e13f7844c920e207034cf5037b81f3c8e0e492d09574bbf89df44ed8096f513e22f9c0bfa85ca505505390226a3ea85ffa17e044f898ba02bc019350c9ca7814e310640405b04f0084506822f7d0401481904ac8200a18014fd485a402d18a00d09b2172051ef81c210e148e1646f3837b80df00701071b01bd80e340416445b8167408ec85b54c0ea30d8c3c4100509588c8e13d089fbc12fe845d023c21c050e048de7037a837980df8041642ce812344058842242780c6f838429ec11bce08b7038084788200a1801191c27cf426c85c8147be07084384a1c291c2c85b142da2379c0dea0dee037c016700b3a073e039901bd80e5c0c6f420b2313808d49ec64f4227c802d8a1ca947be8dee022e932a8200a12b10c008c8e02ce016744f60097f422e811e10e02870346f3837b81bcc072c039881ca8082c85b44235031bd189c05b616ff0401438421c291bce0dee038081bd84ee223be0bc41d3609588de60384025fd08ba04894f1b04ac439f239fd1bce0dee038401c0c12fe845d08f1040146f301bf4082c8499023504318200a37980e6c0416424c8bb78200a11e1211e870342ce837b8082c8e0e024c894f85c7847882f1079282f10f1686a721aa10d0406864dc1066953b005d0d142c8682027281b803b92064d4dbba19f4d22c2cf8211411a820b42e3c2d8c24f80b9420301e9d069c434101b800c9aa71a0c9d046c11dd05394ec905e20f13045d147f09574256815753a5435390d5086820343036bc0dda06e22df505f644bf0e36471ba379c0dea07080381236a85ffa31dd0c1493251b6f07c451f09fa582cd1fa688bc07018bbf817284e468686035401b641b9c0dd6050b214294e58064e437021b8d0d040d0e037681af84e5a05fd45ffa19a519bc8cf6033f016190ada06664617065982fc232785ffa18540c149dc9431181a080c9a97430e5986e1835e81b440dc40dde0326a19394dde271a4341271585ffa3538142c86153af90cde0cd32713112485fd84aba892c334c100117fe89b7026e013781e9e04080302014251a9c8d4f435421a080d0806860347034b80d3806a106b781bb40d9a06dc034901af40daa06e20326a19390aba05e205df09bb118ee866942b705e6466f4255d0cd2896f5372068e52f7c067d0321217e84aba23994474a06d339b17be3ef9040045ffa9b5d136e04dc079f03d3c4d5814260cd2a6c81369219b00aba9b020aba9a7608c2803a0e10870a46f3837b80e0a06f60bb304a982bd04d1887da1574bbfc9b0c17fca0f50bfd06d34d1e26b28ca5249685ffa64d11aee86bd435f21a080d0c0d0e06d7869400d5006e30ee3060a919b112d85ffa9a91356c1c190dea1cd20bda84424076182a1a9c86a8434101a180dda06d5037108174326c2ffd0daa86d64343034380d8c06e341af06694bbf82ff90bfc9bd1513e21a080cf844c217fe8669460781820193c0c9f0328019440cda066e03b481e141e1c07ac07eb01fd01ffc06020302833584b468505133e81574d17410c84c8a85dd04aba17880aba066642f002ef80f2aa5bc0374a1ba91bac87f8434101a100d0c069c06cf81ad80d9a06d503710193518fe04da0d06a1c150e0c8e0f46f381bd40df0072c039881cd01cac07401326042b50be805fd42f60131033c40ff742e4016692f64255d095a05ee02fea2f980b440b8f4c390957530ca12b44c7ca5cf03caa157123b4255d0aba0666523b01ba51bac8795434101a180d020d6f036a81b8837ca05fe4326a1fe117cc0996063f81368341c05a205c783ef90ac015614382a383d1bce06f8039601cc41cac05be42d8a16682db4255d0aba260d03caa5f15087a087e0342a1a180d3c096f4260243d92f00979812ae86664374a1ba91bac8682034201a180d02069c035b01b5437ca096f45ff21fe10bd804c4026d03fdd33c4059a02e4025590e0c8e0f437a81be00e680e5603a007f8c2eb41aa00d8c0a16428526fd0200419990dd28682034086f940bcc1fe20800856202b0066ed0ccc8fae47df215f40dd293244341014180832068106b781039084a2a7e0cca86e9434101a0437ca05e50ff117f82ac30400434d01aa0094884a3450b214290838669212ae869803699770846fa5a582f1019990f2a86e946eb215800d04068607df235bc1b7c06e20326a96b10aea19f00c8719bb42ba064385f304d18d06a383d0df00e5645cd04c047bd05e20f2b07b8524a01e550ac621ce12ad217744b22a5944ca521c291bdc0e7608a6817803fc417800ff09a05229b256d05df06835340a07054707a379c0df00de6038b014e80802895742892144509c409e612a203eb9156e06664374a1ba90d04068406b781a580d6c054142a1a15f40982048642a7020b82ece3efa0b1c194a438421c2931be0de706f701f0d0e2606f6073b014490a2284e212a203eb90ad80ab7099186669285094854a8a858e0ca521c210e1498df06f3837b80f868713037b039d80a2485114271095101f5c856c055b932492a086658200a544c300417b44b7c255d0dd28dd646eba1a080d0c0d0e034081a700d8406d503710363817fc85fe4326a19390bd80be6063f818e84a4c096f426003fdd0bc8053a496f04c81261014e849a29436171e5de609b424c04264019950dd28dd646eba1a080d0c0d0e036101b540dc40d8e05ff219390bd8063a029d093c80ff08b8f02f2977992602132049d204da1273a1a080d84053a0332a37591bae8686068701b540dc40d8e05ff219390bd8063a127901fe1229a85e5340b05ac42d6a16850b2c042307fba5a0022648b8e38f5053a49cd0426081d06e90ccb06654374a37591bae86820343034380d0206c2036a81b881b1c0bfe4327217b00c7424c2126881fe1229a85e539630400524a816a90b2c041a026d03fdd26408b8e08992108c0e049680037a8397c5bbc1001109c16860cca86e946eb21a080d0c0d9f036a94698200210682ccc12b122648b8e0380a1c0d20e20de706f701c200e620e0e04bfa12a92f3a04ce0b8304014256245350bcc0739473b21cf11bce0dee037d01c140e1406f90ca5025fd09548956424b15b48d8c8401901c040082af248883002910c491c16c2502a05118389a1c551bce0dee038401c0cc504915123b42399448488ea0da686d5434101a180d02069c034d206882d085ac834101a100da606e003680904c2ff451502004100112ae85e203332669d0dd28dd6437621a080d0c0688034081a701aac0d5f06df01af40dc40d370856a19350c9c84cc04cb0265c0c8685864251a12890830040e4213014a10a30144e12ae84ad02600237c487a85e10334210010dd28dd6437621a080d0c0688034081b541a6e66c20e728e7646f3837b80e02070a31410bff4334a8f790c582431464f8194019ac05e202af08eac33441721202490840f488f8215ee057c032305c2839ca39d90e788de706f701be80e02070a037c85c80435044ca08008bff51f0226d8136e04dc074f81db81e7e07a203d403d5c48241e9a0cf4333e449219360b9024040797215700a108d4e435421a080d0c06ed036a81b880c9a85e240bb0401429d01138229a8739473b21cf11bce0dee037d01c040e1406f90b90011e1211a8f8a0b448faa0b90059a37030401429c811e111de88b702340416919e84ac82e4016c50e50872a46f3837b80e100703314b045c082d059a0ff9055e4749238c095923bb42ab0100117fe85e211ea226dc09b80f56115f23d185ffa19a5476c8e9208008bff44db81378080a04080797215841e6e848102b6815010d6c8684034501a640da88b4645ca859a02e405f4508b8423e17fe8669519ba156047528c9f0328033591d6c10050c0096c24288a13b013ae54460bc40cce4cd3a6728374c8e99474885e30f49237911cb819a50bc4239f4369a8c14c45c1788461a8a82080284ac45c788b99469c8d8608b8668a09588e9f03b703cfc0f5007a44797211380a740b8f117321ca10e548de706f701c200e06097f4b9020219172a17200e50872a46f3837b80e1007030b90011e108b85f4608008bff428288d89136e04dc11b721b550d0c06a803198508915a217880c661ba00bfd1720371104ac438401cc412fe85f6046b85c18537864682f122f8839421ca91bce0dee038401c340e5807310381825fd2e4005f6046b82df911de847542db2162008b8668e09588de6437a21bd91bce06f506f701ca00e64070a0396816c112fe859a02fb0235c0b6c2dfa0e10073104bfa235c0bec2dfa139e103a466a8cba279689260bba055e02f181fe00f4822f81186a2dd8334a8bd519ac8c96080284ac423e023f903846dc8fc1c34bc24ac100117fe85e202af08c35136c09b7026e03a7c0edc07a207ab81e750f48a311431981421374006a84b6305fe87972113845c822e50f4d09574334a8c140bfc8bfe503f219f80988526a0cd286d3436aa1b590d0406860687036bc1bac06e3088f0333d0cf419360c6622701137a19e9179232781eae8ade458e8505116ea1da41e1c07ac03fa01fe11f7c844e117208b947fbc2e3d0c841720c0cc1ca11cae8de7037d037980e720e2e4515066942f101578456c840042028102045a0181f434101a240d300441304506d3436aa1a080d0c0d2e068b01a68092a04410947040045ffa8a740abc05e2115ba26dc09b80f2e4319814211a9c86a8434101a180daa6f1a0cd2a2a04c4586d3820022ffd454089b7026e03cb90bc4055e031986f1936f014220a728a9a0d040d9f449305c802cd022f80b6a908f4bd987288334a15782e12893617fe866943040327c0ca007b842f101578199c86e946eb21bb10d040686034401a040daa0d370be298228200a18010a7416c24288a13f409f860d20dda8dde434101a180d6a06b331010a6f0a5b0669466f21bb51bbc8682034301b800db216d70ee48193936f86dde31f65d5a2f8a86814342a343d0d0406860344035dc0da606e0034f037781b6c16d7449d177b16fd06c60b5b04ac438401c3409a225fe095887080392025fd0af4155633941b820e26871446f381bd41c7c0722029ea1a58fa5864d82f10447903f413102f32607e0cd2867c0be909574334a883c25243b590ab86cfe080084a342522213d034c113430601e2a43a80633446f05c508e5095742fd182090efa88d10c641fe2446486320ec121db04aba18c80fc807ec07f701df80bc4111e42af036bd0db086d946db21a080d080686034401a601aee06cc036981b400d3c0d0f02522128d40d022124256826580bdc17f212ae86694854a1308098221d60bf9199b46d7a1b610db2a16a434101a100d0c0695034c035fc0d8806d3069781b0c0d3c0dde05ff287880800895750f6a12b4098418224250a1560092a8402042b016645ab4100112ae896f44cb0128d09428ab6048721008083a05a116ad09574334a5d58bd2487740c641ed60c6460c208981e3a0c641e921fbe0fee487da5b3cccdc16190cfc17d209a604d4026a886bc437421cc43caa11303dc4255d438a07b107b701d441dbe17c4436321c210e0a113076b411303a6486e10db28686034f011300f1c07932e0d0f2e422607888200286c53060999b42030102421e63c7e0f6a87b333370631062f018d00ff0076003d201df900f46634200c17190ca411b0dc442b7c13ac2a3a0bc081fa0946982204cb096f845f0523829a05fd10394333d432c128e0cb004850334212910dd886881a6f05a202cd05b08ccd040182e3016882da411b023b4100509588453022a81d491d5e8754429c0275815be641e09548956449781264cf7c60c0089a1ed60cd2867a046701538d3cc10050958860042c90164c1d7e077d03f6a3f790f6885b3429d01720211e8728422f15d986d7a1b650d040686036981a78c4542ffd187c60a640a43f3a08008bff44db81374080a4c6e122c0489302f056e022c0a3682002255d17fe88170206011e811ec060a42512619c6d7c1c251c2c86f5037c01c780e3466960e30071d334b18ae131f07054707a379c0df00de6038b176b909c823bd08f088d6023496808c72155f8380a1c0d1bce0dee06f301ce40e2a65e631be18e40b90103a86ef205d82f3078a82f3074d84aba19a50d9806d3037002ff90bfc864d433e017b919bc84ad0ce406ee82f20f1e82f2079185ffa19a51b5e06ed102ea5be819bc86d54e5aa19e80d0c061306eb066585ff261fc0da686d44327219350d0406840364036bc0dda0d9702e482ffd0cd2a0f82deb0682036201b800b5885ad4326a1888165c80de17fe8614030985cd84aba19a50c9a867c066f21bb50ddc8682034201b300da005ee425685f48200a12b108260414023e011f408fc08fe025e012f41e1e209005ff217b04170855e02f20ed782d6a185032741801191c053a022601368129c870543832383d1bce06f5037c01c900e720722038b01d00229a20be02aa22879189e04ee18dd06004647013f40a180c6e430c854882af018011dae84da025421c150e0c8e0f46f381bd40df00724039c81d200e680716104e82adc0eea855d02ac81dc11ddc853a02260144540a8144a0c00866a455b815640eea8eee42e9a1968196c0675430822bd80c5215460da686d5436b21a080d0c0d0e0376837580dc6064e4326a2ffd0cd28cde433d01900406e86130ccb0bff4de321a080dc006e90327219350cd08ccf43098188501bc18882d645dfcde4427582a3417490b341e0232e22eda12ae84c30bdd0d3f0c11096f841b040e84aba5e20bc9c1b4d0daa86d6434101a181a1c0daf036301b8c898c19a52f2817fa0dc086e34c3fa1a081a1c05ed036b17f58277013f430841668dbf4100112ae9752102185be90dda8dde437821a080d0c0688034881a141a7e5d1e08008957437021b910d040688034081a70ba9c19a52de819360d0c7df20874609a17fe8669430526ddd1b5e867c30bd0516147f0505404105a40235107a832e8cfe8256216d5211e87284395211741bce0dee038401c0c12fe88d711df05e40319a01a85ffa1fb0215297c30c151cff4e9c07d510b341f6e0ffb21df00f467e9a12ac84aa4244916682be067582b881224ffdc19a519bc8c774376a1a086dbc19390dc086e34341034380d7c188d42bb016193f06856d2f7d097f45ef898f830e0cb78f5ca17d84bfc2378268c100509589fc6423e011f411fc044d3fdd063c0c211fdd0254a1c191c1e86f5037c01cd01cac074002ea217200c008c8e02d8a16d50c50061918df060042c6016340b14056204a7a1c191c1e86f5037c038dc0e680e8e072b017490ba88bde065ba18640c38063c02daa16e0291c7eb50d040d4e0370019390c741fb1421907eecfd34118020b445d4ca5410050c0089be0270014e409b408be0aafa148530581c0a17fe9dc9050b21854e9941bb40cd284da022687e250cf2337a0ae8161a089a06004647014e409b408be02e40557d0e0287024381a379c0dea0dee06f301c201c6e0e0e0395039fc2f4685b142daa16280c501c0618df05a2372505a202e305b18335214e42abe9f754380a18f4fb7c255d0dc698ba468701af80dac1ee30b0d0957435e81b380daa058642fea13102f7419a90a72155f4e3fa1c0517bc0de73261095745ffa19a50aca0ace03bc81e800fc0095f0e0f064d11aee86bc4cd7a1a080d080daf0cbda184c0a7204da045f068641f3e891702b11b568f08879b93ce61eaa0327219350c740c7f02f01f488b83019a53dd2337a08008401425622ffd0c0087e403d283bf83e1484d202c105c190d38869e429c822f80d0406860344835380d6a0685036c844c90e02870246f381bd41bcc06fd038c01c740e720710071b87c3913cc050602130188c081c860a4417010600c220613020b25cd10a8a06104235016a00a2c87d34298210c50ac4099e33d505084ce081388396e7aca3d8404da020022ffd0cd29ee24341035380d6a0d770369836dc0dd205084cd0031dd0c261ee9066f237790d0c06850207210600a721e750d06a15800ac40fb743e9a1999152e150e12ae8669433e819f00b0c98bc426205fd85ffa19a50cd48daf0376833790cf20640029c822f83cea0b8e0899218290e02870243088379c0dea07480388038dc1cbe067542b902f780a468b77459f013c5122e056212ad0bff4334a185418ee8db74341036bc0dda5bd6122c410e080284ac46f301c200e1a04164cf9097f8200a237c3cea0b8e02202255920e204232b6904004200a1b810dc48682034301a041b5e06ed03540375837ca07e403d283bf80a7204da045f079d43d0a84e2020c8103908461e87020b22458167c042246fba1bf11bce06f5038401c08c51c3799319c1bda0a108bff4334a33793cf89e7803052683513dc79e60ccc9a0d432f015807dbc32bc341a85620fa707054c610e0e82f007ec8d06a38391bdc07033131040045ffa78243cca859002c88180c0fd89bbe20c30bff4bbf879400c9c864d4f2f21804eb6c2ffd3a648615050b235391a9e8682034201a700d9a1de54269813500bc042a60dc086e24371a1a080d0c0d0e034081a700d5006c6035f028590a149e3d42698135021529d680ef61ad88200264d03c561df60d6c21e94139c09cf029c813680fa6840e42b1013d009ec0fb74c3802e38d914100117fe861e0313027bc13dc04f5020721398083c10610dc681e941f6e87d3426d022f80ac0091704ab21c150e0c8de7037a81ce41c6e76d208008bff4219078243bac87a003d1878103d2c100117fe877903be03bf92efe1df64300877103b9286820340877e10dc48686035401b18eaec19393af8193617fe9d324def877b00c9c9de5430a85c19142c9b780d3906e0437121a080d0c0681035401b18ea5c255d17fe86694327219350c2a1b7c450b219f00cfa06a842fea1a180bdc86bd3351040045ffa76fd0b20059103f0018180fd89061436221a080d381706360d0bff46a701b800a1486230c9b0bff4b83261bd0d38862337070401422201120082c8de6437b2379c1bdc0e1f071b01c64ecec100117fe8600437021b890d040686034081aa00d8c0a164285213880c4c09ef020721398083c106103e9a2b7c0c20863c0a47040045ffa75d43b0a86e04370a1b890d040684034301a040dcc06a806eb028590a149d870e992189413de040e42731b0785ffa1804d8342ffd0cd2864e4326a75f10c021b7c4336019f4d67419a5335e1d32463ba64d00c80188b1b6f0bff4269813503ab01d324eb4019390c9a8c77431181b710a1486841a9f040045ffa1b810dc48682034301a040d3806a80363042a53258850a4313027bc37e2418617fe86010308875250dc086e2434101a180d02069c035401b182152992c4e96050a84aba2ffd0cd2864e4326a18e80c2a1734450b214591a9c8524034101a701b7c096f4336064383c181ea41fbe1d2402f00fee82b8897f85ffa182935b00daf432721a08dc4c100117fe89cf061785bbc20747000d06c37b80e0644ca0c00859a0e8c043ed396a977f4308810c80a7204da02e4073acaafc180109a40539045f011340b90155f4380a1c090e068de7037a837b81bcc0708039c838dc1c1c072a02daa16c533e6862802c5070183084255d0c0086694e7122f3c0bd007a907ef82fdd2efe9bb80e5aa10c81fdc8611029c813680b90155f42cd01c050e068de706f701ce40e54061042daa18a02d8c100117fe9c040e55a1df00f4607e00203010240c0607ec4e5b2134809a604d4026b040150d040539045f011340b90155f4344835380dc00701438121c0d0880064e46f381bd41bdc0a16431d037980e100e37070701ca809c419f342c505238de421b51335a1b5a0d0806dc18ef0e764d02a37b80e14652a26721ca22de6255e0cd29c300e4da135030de9706434e234fd0d040688036601b4c0de005ee066f219f05fbc255d17fe86694e3c21a081a9c0d77036601b4c1b6e06e005ff217f90c9c864d42f7231dd0cf804c403008185419bc8586428421bb9149e068406df8643829c81368117c05c80aafa2ddd31cc1c0a12ae86694347034b80d3806a1035281ac81ade0daf03768337938ba9bd002ff21b510dac8dae4342034380d1006cd0371835f80bdc864d4262179982002255d17fe866945ff261fc0da886d546d725dfd371e064e4326a1a100d0c0688033e019e80cfa0642032001ad81aec0d160354035f80c148586430a8184c3340050842202233809f284180e1aa12b40ada0a76337d095744b7a2b79099a8a960a8709574334a15940acc077903d00257c0fc8859a0e0f016190d788d7e434201a200d9a0dae02f70bfe8300213480a7208be0226817202abe8701438121c0d1bce06f506f7037980e100e37070701ca82f4685b542d8a16280c50154b431e030d8291c6f10378e6ffe122e09564da91132820021a041b5e1be50df821b890d0c06a80363064b10a1485ad42d62215c083c103a17fe864e4326a6f910d0c06dd063ba18540c28192c4b7885ad8ce5840085ffa1aa00d8206c60dd8992c85ffa1b310d9a8d9e434101a101a1c068106a781b840dbc192c43272185463bc1bb412ae8669466f25ef90cf8067e02620508c326c6f190d046eda0bfc9ba0303f040045ffa16400b22060302d521b150d8c8684034301b700dc466a62efe843c37370bff46db81b800dd217dc0c9d061503052188c0c4419c102cc85aa8334a1f902152986f434e234fd0d040688037481bc0bc5410782d6c19a50cf80cf60326a5b64667c10010da6977f43411b90856f8158813be151a089011d20dd219a2341a97f90b63086f2ce906d34dc0177f83e5214d87bfc17b90d041b321b6e31de171c08be11dd04482663055a05578f9e834103538285416882d8c1a080d025eea0b8c16d61bce38da17fe8615050b269410d04353a17fe970a0cd306860db304a34ccc05fe820022ffd0cd286e04370a1b890dc68682034201a181a1c0681034e036bc0d9a06e6034d01aa01bac06d6050b2142921f609b70da88607d193e06500ccd05c802268255908f0993b1c1d0669466b033dc0cfc05780577815d80bfa85fe42ee86ce4367e1b4342f1074c85ffa6ce80c1489ef361b040044aba11e811ec04a01dad1b3617ff0bff4d9a81829185c199a17fe860104f786c4c362c889f074b03a781d6c075e03b281d610eaa8560026d029bc08d81b2245c79b118200a41c411de87014381a379c1bdc07080707012a92b280498082d09574d86a12b8d5046c41089a05e00ec105e00d86a11343bf4100112ae840e44b7a13980bda06590ccd040044aba2ffd0cd29adc42b306b9835d886e0437126b610d040686030201a041b9e06a806eb028590a1489cf06170103909ec18b3467b86668334a19350cfa19de0d18a43ecc7e4100117fe866942c8016441fbe1a720326a19f431f868c60cd29a61466b819b0d674100117fe86e0437121a080d0c0daf035401829136e285a12ae8bff4334a69e0353e86040bbf86ac50dc086e1437121b8d0d0406840343034382e860d760354037580d7c0a1642c322738185c0ade4262017f519ec199a12ae8bff4334a19390c9a8615033e028590bfa8d4f435421a100d0c06cd035e81619098805ca0bdd040044aba2ffd0cd29a454d0b226dc09b804de020401a08142c868e069701a700d420d6f06a7a1aa10d080686036e01a480d7a06e202c3219390c9a8c77433d019f00c84051a02b70153811cc096f446701250266c100117fe859002c88180c34e29a630dc5064e4d35828590d54868806c79a3b8d32016190a320c77436e21a100d8a68ee0d7a868603631a3b85ffa19a534861a5a479f03d3c0c0868fa17fe977f087d8691534a0868206a701b80142c86150c9d0bff4334a36bc0dda0cde4c9a265ed0d7a8615034301aa050b42ffd264c685a17fe866943f003f7c0c060cde4d0b21a08376c4184089a1fb208008bff4334a26dc1e7c0f4f050b2622c6a7436fc1a9e06e133ab06664caaa1ba50dd48dd646eba1a080d0806860687036f80db806bd037101aa40c9a8a1642852190d149e1a0f0b0d0400434b01ad8ce8c35381aee0db70370028590b0c864e428c8c7782ba8a9e8200a12b112ac84aa448b01224125e049920650401425621ce51cec873c46f3837b80df40705038501be412ac84aa44978126433da25fe122c04892f6b059a2f470496023684d184f3854e8200a576c2564243c20b41a7128da1a76095887014381a379c1bdc0708070705dc44bfc23fc122e05421f5d0428081d06d3436aa1b590d0406860687036f80d5006e3028521935149e190e17dc13460a828542420e04868341068184cb85fd82b705868437992883410367c2fa41a100da017d20800841909d3054142a121070274c10010a1484190a11054e454f213d8249c15880ccc8fae4374a37590d040686034e01af4215a856d0b0d1454304506bc435f21a101a1c06dc0371831dc327413102c341788317c333a0a2a14ba0854103a09a28937082d0431082d16c50801054e1f7d06820d390de732d30499082d18e817ff0448022204168b63069a82f10157809448698434d21a080d0c0daf03711986822084a482248111420b412042a04100508940446082d0558330b111e0c9d040044aba2ffd09b804de079f03d3c12de85750248854d8c9a25b5ca76410050c008a6e02892144513ee09f63069059d082d18f10e51070812ff057502488a9e837a81be00e4a072032cf0e3e0392014f02a941005112e088f082d04014382a383d32448de7037c016701bcc0716072b016cd0a2485a604ef04168319815740c9c96d90ccd0de6437b2379c1bdc07050385055852f3e12b209c804e615bd0aae02b60586837a870982a68776826d147d827606108984044a0c25c62c82aac15d42c3464d84ab45e3c391437b8381c3b59113c3b7e1cae86fa1c5d17e00e0b0e0f095309574334a15940acc161a0e9019d60a7a2a3e14dc64662556453608008a164284210980878103a080284ac423e011f409523b5e0c0087054707a379c0df00739038b0184113ee144609f41446080284ac430021c4d0e288de7037a837980e100739037e0105912fe8610445b816789d4411383d2c14492f0428fe0e0698ca46f7027dcbbd45c8008ba11d20c661eda0dea070e09a3188119bd17da0be2977f8200a180120c605b542da21841166e0b4e082d0de70e6d063c0276014492f0414820c0086104c282634039cc18c00c5c182a0dea397e2fb216ce0e0698ca4c2ba37b809fc5dea0c00870843852627d1bce0dee0389839d80a2485114276114e8300218f0186c1486117c60c61bce09f624ad0de706f701c040e14628e0c0087014381a379c1bdc0739038a862f43084379c1bdc0708038198a38b6385fe82760512836601b4cc5a41b850dc68684068701b340dac05ee0bfb0cbf0ccd0de70e49048d131f098f438321bd43864190815de295a314e12b2095888be022e83fd81f9c25fe2e40557e0b9011e20fec8fef03f285c80899410050e10870a46f3837b80e2606f6306b07e203f8044c83f74134c09a804d50802a1a080d1206c4043f8b568334a1b810d04607a2e0c17fa0cd2853202c2817f90cf80643466f236fd0d081bba14ee15020dc086e34341034380d3806d60b830bfe8256219a908d80b8f023c22c5c147e8ad60a2d046c0f9505850b832617c326c170c08ec88ef445f03f38b9041a0834c4255d0cd28565056702b3c12be14d22a8115620d3915250bfd045d12ff07f645c78b7f825121291084a103a080287014381a379c1bdc0de6038a9835830024d440c2085124927073982892144513ee4d4608028713438aa379c1bdc0de6038401c0cc1c41bd10bb486f51cdd044e0fdb111e42f1036bd2a4a2ffa082c9720045b84748b8b8416820b227783084113877f45c8023a4113808981e460ac60abf0f1b06f51c6f052245870a5f861f8cfe8221a1008221410d4207412b109b004c612ad095745ff21308252419a50dda337a191c0728039f17988abc84aa82cd05b582cd05b18200a12b10e508e5646f381be01bcc070807078459c20b41a050d0a8d0f434101a180d1006e006ef036d8b7d410010d0206ed020725be908485f060d228694434101a201b5e5c4e1cac86f81c1f0bbf0bab05ef82ff42ffd0cd2855c0ba1a1a081a9c0d770370028590a14864e4326a18540c4605190305216190db2867d2f2d0728488f841685ffa15780bc4066843098c7785df97af82d304168369a1b590d040d0e06d781bb40dc65e5e0802872843952379c1bdc0de6038401c0c211a105a0bda056e024104c58aa7840084b7a406c36cc190866f411c50dc886880d2909574334a1a700dda5e9208008434021c840e872fa1bd4394c459820b4397922ea5c82080084380219840e84aba19a50d028685434101a180da6069e06ef05d580bfc975412df04ac42f3016c52f3a89ae026c097f8200a12a912ac885f2b69067d0b0d0c6f0b6b111e2df5068606ef0cde833e0cde84b7a1208252412640b4c2eda0dea1c1a0cd28bbe088f01935199e867a19bd040045df81291094684840248040e871ba1bd438a417242e741b4d0d040daf0b6b97638b5f0731838a85118844171a8369a1b590d040d0e06d781bb40dc65bea0910255a094689960bfd0b37027681230211410050a2485114276813f020b41005112c088e082d0bff436aa1b590d0c0d0e035401b8c0a148a164327219350c4606150c150bbf02f68bfe85f38cde834a174782002255d1b5e86d946db21a080d0c0688034881a781a1e04724473222bc08b05b4608008bff4340836bc0dda16fa437121a180d500a1642852139009ca040e44f7860a845f014e40a428522456f84f182cd05b2820b211a80b482dfe17fe86814687a1a080d100d4e06db028590a1484e5027a860a8256226bc09b225fe166e045c16ed04c012ff040148388427420b4275c289419390c9a8c762e1d06ed037216fa8341036bc0dda5bea17fe86694320819080c148cde436ca1a186ef4255d09a604d412df069c434f234fd0d040686034401b800db206f005ffa19a50c9c864d463b018290c80337a099817d22c74182a0d5486881b1f085720c30bff46bba1af92dc086820687013941b5e06e3030521904326c15b009c6058646bba1af50d04068606d781aa02dae14222d961b8a264a35de17fe8c5e2b8d05124288229b828241090207425bd08c8103a2a4a36be0ae0263e0daa8ccf43430dd682ce84228371a343836b437590d0c1b560a108426142d05710a45053a0a25068206af8a5782daa379c3944255d0cd2856502b302b38159e075a075b83bbc0ef20f3e03d001f800fc207e903f50257c096415c50b2a218b02cb407b1429a059f00aba0401430025a782d1e12aa122c108a0802891f0b4882559122c04164aa601f612d260f8e4537916484f3857602a6c10050c00870543832379c0dea0de6039c81bf0082c861048b2830d80c34167e08450618030d0b778200a40d0256410051bcc56d20846055d0235059bd14de0f8e4b3981690b3641a042074247c093007d844f396518b3422d78093204aa4218a1c151bce1bf608028600483b223bd1bce0703439c837b80c208e0e0395018680954885f0b63053a08a6a1ce525568de70a7690768b291643827a917f8b2491848200215351ade86b8434101a101a9c06832acf070546f381bf408d4049902d304318200a58e022c8563a08008bff44f7013d80c14840e46db21a20687c14c414de0539029d03e390f7887b14afba13d409e8162c02ae961182002100517fe86310a41a28380c148682036c236d90d5a06840344028d9146e86b00687822b8191e040e43f322959105c05c8023181059224011d6080286004b02220b8082c8de6437ca379c0df40728039e0184120c61f9a08008bff420721a051a1e8682034401a241a9c0db602200182909ca285a080286004af4a1c151c1e8de7037c037980e720e56020b218410b3c0b8f0b6b04aa44ab2247c2bc415d802a6855843ec4100509588aaf02ad01f611f3e892e024401228819445d44bfc100117fe8d6f435c21ae50d0406840343035380db00d1f0358814a10a5284664212019040a1486310c1504014256227982b6615994537814e80a04871143892379c0dea0705037a01c240954957b12ad0916082d0401430022178086004aa4382a383d1bce06f8038881ce41cac06104acca14c414de053a0280a1ec52b34862c030d016c50aba05c32af10b8f0b69154503d8a14d00aba06332b1904ac425522559125c090f12ff07050955041645c7909d8aac81e392ac687014381a379c1bdc0de6038403838ac0c4dfc6a7c1794080284ac42552255910bc04164487824bc4bfc100117fe860042118140013fc061047c72184422fe060a46d7a36d90d04068806a70343c0a14954d0a11054e48fa8ccf85c79517834106e0824d0179425541720117c11e20c820f8e45c7811b0477c100109aa058646bba1af50d040686034081aa00a148436043b040e820c840e824d04aa8300232380c208c6f439ca379c39f453482a80850c08a6a40b8a8ec53502a48952e055b83e7d2a6e05124a42015783c7454cd09dc0de70380951f8300237980e72152c0308213f40ab21f62080289de0277010591f3e84fc055707d8834106d38a79a13882a1c078e4a8a15198300218410e7886fa037c82e3ca74c1f990b9014e942f31071834206b082f311638277013b40c2084fe082d065826490bff426a817880b0c8d77435e21af50d04068403430357c1b5e06ae06eb019a1199e94f7030524d580c4207d84294813e87c742ffd265206130a5b0f9f8817014490e268de706f3053a50b901f9a0d7c864e468706e38200a23bd08f0842d08b2841685ffa13540bc4058646bba1af50d7c86820343034381b5e0dd6037181829199e86210c9b04014a6704ac8200a12b10c5814b94299014cc1f1c87bc44fb027dc26a2102e028921c4d0e288de7037a837980e100e37020b222dc08e888d6029613588a5083e3918be52ce146e09d60f7904ed082d1483434101ab4223c86d84342034780d6006b802942118c171e08ef4380a40b91bce04e2039c92ed827d027d80fb0949603c7213540ab0058646bba1a081b5e447a18be0559088f24d590db08682034201a300d5a06b5068f01ac00d7005e526050416445b097f820b222dc51fc179498442ffd1abe0daf0305230f80c4014a617fe87e442e204e000f1c84d502f08502428a40f8e4a34218b80c60060a46d7a1b610d040684036981b400be817fa28cc055e0b0d040045ffa35dd0d7a86be434101a181a1c068106d781b180dc6064d4327219040c14861402d6a21b810ee103a283c06320a27215789e54100117fe87bc4a180287909c41244463b015780b0c8d77435e21af50d7c8682034201a181a1c0daf034681ab80d8c06e30305228d90c9a8622022ca20bc106e2d5a0e268de7038c01c740a2a046c0296a29790af20c7f03ec219350ab006e342c32343835f425fd11ac4636080089e6027d01f610ab0058646bba1af50d0406860340835bc0d3406c602a6a1248081c88770252210740c6416b60c00853202998160c1f1c87bc431904f2913cc09f604fb813e826a207d849eea20b8116e13304380a1c090e068de7037a837b80e7206fc071b81c540c2085124308818600c340523421122b7c11fe135647cfa1a080d4606b50274854088178e768200a2ffd0c008416437ca1be80e780610430884d590d0406d30374817f9199e8cbe02fa2182926fc1b42275c13c2050f213b013ac13a449d384e807cfc100509588713438aa379c1bdc0de6037e81c200e3a0703020b211a408e888ef4997a117412fe85bc049b843184eb822dc143c871546f701c0c998412342114138813ac13291f3f0600430824ce89c74379c380c100117fe861e0305236bd1b6c8682034401a600d6a06c40687845e50906040e4437016b110ac128e09588600430824d450e748e76423481bd41bdc0474438f01c2808ba0a3e231505e4263506840d5d06840db104ed0277134d85ffa45fc0c14840046d7a1b610d0406840362034780d60482e080286004647027d813ee041646f32379c0e020713071b01cf808e885124637214b00c3014860958870143812379c0dea0708071b825fd0ae228fe17fe8d6f06d781539197c182a0802860044eb813b0082c8610437ca1be839e4100509588a1e4389a1c551bce0dee06f301bf40e10071d038184cc4082c84692671070146f38739823a223bd265e845d04bfa12580b7810c6116e046c08e904ac423a214c108ba0af712ff070308f10ab706579324834306c6830521a086d7c19a10a8286ea434206b682002103910fe868143410689822c8a3685ffa4b750c58062e0318018291b5e86d8434101a100d1806ad035a834780d6006b809838144522ee4a5a13cc13024211827d808cc449e08008600494b04aac0a2484e2097683e3913ee04fa030821f6109d804ee03de23e7d0a660a36455701501106c1166080086004299014a10a52846646478213c146e07bc4276027580c208f9f427e849e03ec410010c00918f092001ef10a661286094b01449143c862904f304aac0c20861102f004ae51b5e86d8434101a100d8806e00374834780d600dbf0326a483117fe8524027d01f610ab20ccf4310864385ffa4a7d0c148d6f48bf81a081f1c86e00374813e80c9a87d8431081564667c100509588739473b21cf11bce0dee037d01c040e0a070a037c928a85ffa18440c14917f07c7213e80fb08cbe02ac854e8200a12b10e268715438b2379c1bdc06f806f301c200e060e0f020b212a912ac883e23cf040143002138824888c7603f32493424ca89e6093b8184113bc041645c710718557054d820022ffd0c3c09f7030523e391b5e86d8434101a100d1806ad068f01ac0146c8528422ca10082334100117fe8600492a818410c3c060a46d7a1a080d1806ad051b211650804082f22f507130a230401430022778186c04164288a37991bce1c4e08028739439e2379c0df40705037c825590840105a146e864e435721a10370c100517fe860045170444823cc11f3090fa275c09d809d6020b218411f3e8de6430f0379c0e0a0956447f81780156e10fe435aa1ad90d04068406d781b840dd4060a43272184c334410010c008512450f227980c52061043088178024028daf436c21a080d0806c4068f01ac00d70120707c7214a108cc8429021205ac88dd813e8095487d8448f8156488ac2ffd0c14917f07c7246ec23f4891f095504fa03ec21564222a91ca46b7a1a08374c100509588739473b21cf11bce0dee037d01c040e0a070a037c9105848791008647014c80b060f8e48d581449143c89f7027d01f61237604aa44ab2247c11fe111546b7a1ae10d040684035181ad40dd206d808e2a379c0e7c0c6e45ffa18440c1485e0065f0ccf8200a18011bcc0739020b21841105c048a0308813a487e410050c0087054383238391bce06f506f7037980e100739037e01c0c082c8610430d111b8200a2ffd0c0089d7027602758082c8f9f46f321be51bce06fa038281cf012ac8610447f8187821fc86b5435b21a080d080daf0375017800cd08caf0c15118723110c4e0c2104ac438401c7412fe8af70a5b046a2307070346f703838093212aa226623be0e728de70e0b060a4320819350a5286e043410d5f82f0114a855b90fe86f3871d8389a417d1bce1c22095889f602348144508e8914d422e81ce51cec8de706f701c140e1404aa424b097f822e07e685c790718200a1c050e06902e46f3837b81bcc0739070701c54229a04aa44ab214450840085e082d0613192d0713143d0c77192d0de7039c914d827f06108300218d80c6a184208008daf46db21a080d1006ad0362036dc0dc00d0f02d6a1939081c841e0597820dc146c31de17fe860a43108333d0cca8ab70cb30b8e0fcd0b8e2075112d0c9b06e00c9b05c3081d07e685ffa16b50b588b2e0311060a84fb051187c7214c82944100508d809f6023a210590e028de71bcd0bff43168317c305412b1116e0422423a2243c11ac25fe13cc04fa02a687d88200a12b10e268715438b2379c1bdc06f806f301c200e060e0f082f812a912ac84164487822dc12fe84ce08e904e204eb015007cfc255d0cd28bcf02f405fd825522559125e048912ff040045ffa1130089a1023429a042982196040e4340a1a0d0d0a8d0f434101a100d0c06880351835380d8806e0036181a781b6c10a94856817100c68064d4327243450c02061402d0906185ffa18290c4605094285215682754100117fe844c02268408d214c040e4340a1a151a1e8682034301a201afe06c4037001a781b6c10a942e2018d00c9a864e463b042b40c1486220830a16b10bbc166612ae86694336819b84b7c255d1fdc07e412df040045ffa16400b2207e003f62401520c286820d8904014849025591c1c8e0f46f701be00e060e56023c220fc2dac1005107c0421023c241e02dac12b108f088ef422f011a04bfc100520fa04aa47072383d1bdc06f803818395811de842e0b69040142160217c11de85b44381a37b8395410050e0207050477a10b0255437990dec8de706f701c040e0a070a025522559095884784477a1318099c25fe0b900b360b6b05c4031a0b578200a12b10e2a871646f701be00e060e0f02552255908580496023a213184bfc126009f804aa450f2383d0df01c5a08028de6038c01c74082c851504ff011a4296c18010e0a870646f381bd40e7206fc030822cfc21141005095888ef423c211a811ae045c022f0105912fe86f646f7070a830021c050e068de706f701ce40e2a0512450f218a40c6c18420800895743d881ecc1edc040e44b7a1a150d0c1a7a0c00854942a3218640a7a8610439021be073bc18011bcc8def437ca379c0df006fa039081c800e78053d0308218645474100112ae8681034e010391fbe25be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21145 25240 == neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21145 25240 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 76, 78, 86, 97, 106, 113, 121, 124, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124
