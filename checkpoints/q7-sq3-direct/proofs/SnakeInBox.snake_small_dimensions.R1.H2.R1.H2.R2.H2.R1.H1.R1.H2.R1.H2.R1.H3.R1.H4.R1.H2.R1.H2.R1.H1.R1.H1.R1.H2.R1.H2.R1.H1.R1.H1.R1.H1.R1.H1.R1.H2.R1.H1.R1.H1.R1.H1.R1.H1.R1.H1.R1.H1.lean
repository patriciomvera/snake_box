import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015053)))) (.fork (.fork (leaf 97316511015049) (.fork (leaf 114909770817679) (leaf 97316510998665))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57728185999369))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 31339638464533) (.fork (leaf 64325255864357) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508503) (.fork (leaf 34638307581975) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821735768226848834))) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 1646665))) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668906181)))))) (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672078421))) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 48933972254741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327403610133) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 135804653068487) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129722695761)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 141303956283625))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13691347020))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38387613732) (leaf 38521847846))))) (.fork (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 41478251061) (leaf 5128809))) (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 5210739)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5292669)) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 44297167421) (.fork (leaf 44834103871) (leaf 44968337983))) (.fork (leaf 5489301) (.fork (leaf 45639508545) (leaf 5571231))))) (.fork (.fork (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021))) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc7f6df3f0543990ac119c09376f8398fed0a88075803ad01dc00ee40786078783e1c0f8807c803e603e68095064f2328583cbd111c5fbb45cd5cdc824701118174e0937433538fed12bc054402a4015240eb0075a03b801dc80f0c0f0f07c381f100f9007cc07cd012a0a83c861e0623df84b1fda2dac0b6c0b6e07c723e2dc8640f2f422301005be0e63fb43ad01dc81e1e07c407cd191cd0c3c64d04537014e41eec8f664837a2658174e3fb6424081d05a3b20e07024ca38199dad924d0ba25f0731fda1d680ee40f0f03e203e6820de8c4b2209039f90e808dfb038001cc00e780710049ba19a90bd263fb44af01d680ee40f0f03e203e6809500ce702f0992790ad464a703d1222d83f94e0414465016c2a0b58fed0a88075803b801e181f0e07c803e616cdc3d558fed0a88075803b801e181f0e07c803e6168f40f54e05f0f45099602e901005be0e63fb42a201d600eb4077003b901e181e1e0f8703e201f200f980f9a0837b47647f6ccef403a0a12650f448e0703d523818b4780f76705d82458522a3d9ac7f6e43e42b502b580a3207a243d5391510be0df0731fda1d680ee40f0f03e203e6814dc053907bb23d99174e5b7128ec819a50cd08cb6032881265b45c0600448b541682e917c1cc7f6875a03b901e181e1e0f8703e201f301f345b55472ba396d1bf6070206fd0386c6eb813a307b3351987bb42658be0e63fb43ad01dc81e1e07c407cd02e9c8824603863b7db55b1fda1d681e1e07c403e603e68111d831abe0e63fb42a201d600eb4077003b901e181e1e07c403e401f301f34098a04c702af80ac005620b8237a810d4086a14351216d816dc068a068b834681f168ba706ad835981bb40d2b035b03718088c4ef403d121ea9c8025fab1e5f63fb43ac01e181f0e07cc0b6162458200a17c1c77a882704cb82678133e04d0026883a7c0ea20ece03b403c380f12078e078f03c981e4e040e316a185f10988098a04c582af80ac01704435021a850d448d4743450345c1a340d1e06ed037dc1b8c06f8054381118be0e63ca45b582e9cb8d00efe4b615755b1df03bf9aa6e861e05d39516916ec0b7703c121e311e2cd9a89c2316c2aa6f0401449bb8dc90820041102240225c089804ae03a701d400eb2075c03b003b281d96081b04a798b50119c04462f8398e10bd40048e04cb02a1c174e6386430f18e212d8486e14345036ecc7280ebb628781d7916ec60a311bd5f0705bb823791c1c8e0f4384237ec1bfc07001c33838581c35471ebe0e5d7f1d4d0b0b05d3d81085b5816d816dc075e475da17c1be0e099605d3823791c1c87086258237ec0e000581073f0396a8b3d8dbd1dd40fa6c453636b432203be81f8d892e08028937424718d1508ec08ee04ad03a6c1d9e0771077903becc5a85f0704cb18d2916d60b6e0775a1118150e0ba7024b2385d1c36870e46fd81c081c0e0e7e074b0396c0e95493ebd400a87022302e9cbf7786420be0866a454398bf119d6076403be01e481f2e0fab03f1017f0c5a808ce04cb18cc50b6c0b6e07df38b4c7dbd7a80bb468b9a319581e7911178c3e161604462bd6a18782d84bd994370a3a390e94868a06fd8381c1b760dfa070f01c386ef03f7003dca1f0569fa5b7c03d4336e00a320fb75fb99143c7df410050f3c862a1ecca3a390e92874a46fd81c081c0e0dfa070f01c580e34070e024cafdc009348917b45f08ce3125a17501d7e0778078d83e3c0fa262d4316aa277cc5ae8b6e022302e9cc31ce19043d722af80ac41704435021a891a8c868a068d0346c1ab60d6606bb81a300d740dc6035905b08b5a2568f83ff5ea005d3e190b062079c856360cb82dd01664c5788a6b3124a29b80a7205f0433522658088c624a45d3819200c94168643e0a2458b48cda414565037ec1c8e299ec504048e04cb02a1cc56c8644c495627802f8219a9c506044605d398929191e064803be01e481f2e0fab28e1988ecc546861e031518a7c3cf41005c4a685944579b077af8398a411c1c870846fd81c001c3c0e1a03a40fdc06ef00cce43e0a1ee515ad5f02b47a5b3203d4233390f608e8e43a5368f01bf60e0703e0a38780e1cfdc20fc5892a0988098a04c5989f50fc5892ec4f68f97c4970ba60543989dd0ec9892ac488e27443c9624b8579810010802893642f8219a9088c0a87305ea323c0c90077c07d5988eca386094b420a21a810d4484220465016080d140d1a02ca2356c0d18061e0315010310f3caf8e427015f382f8219a9150e0446312522ca9191e0648c4770a87022360bd8223182f50f3c862a6e4f5b36b4c5058002f8219a9c46c8c8f032401118150e0592472db68910e040ad603a48cceaf83988b15a888dfa4703237ec1c0e0e5703a0841bc2c8d7c1cb6c48569b6e9040142f822b6815be057002b883adc1dce078807c301f480fac621b42635df6b065977e116d605b605b703e7d0f9cddf67108229d8c41e1e66c418888e03150146a7f4c1e65c0ba05d105cf16cc0ac86473c23a39691d1a3406a206a581b080d8c0dd706f7187a51c3c8e1f46fd837f81cae0730039a0d63dc32a885f02f1013e113e48bdb70c182ed81e8e88b61695093770e09875812be8976046596675177408f605eda17880b648e6746fd81cc01694844e045b150387a3d7c1c08b40b4a439821cc51ccc8dfb06ff0381c1c6e072c071f0d63d1eae885f302f827c91e8e84d2028c82a98fce424d9176c0bdb42f1186a50960094b42f2025f812f406704563a153815340f47428c8fac510be04f844f921251c30e8d3a586a618a849ba19a90bd2095f4465816c91cce8dfb072b81cc00e78358f42f0a217c0d0004f844f922d2dc30608b61e8f05b242d8a23580c6c57c1169704460543e0b8af8383e980fb2cef40f4d040042710271ad26c2a7db6d60cfa2d274734ad9b81350b6a005f84563a30a8140e1906080285f044138265c133c099f0268013441d3e0751076701da01e1c0789078f03c9c081c0bf6307f83bf9150e0b0b2bb2a18782d8486e14371237191b8e868a068b834681a360d6606bb836281b760dda035b01a880d620dee06bb1848116d605b605b7031fc18fc078c478b384e0174e044604cb184fc0f0085193081368f5154d44a2c27a613a1e0f577b04d302a5f05e57c1ca8eef852be0e0abb055f814e414dc09ea04f382e9c1e0e8f0a422302658a8ee54962a41237ec0f048e0e0513a1445116e09fa446f2113850757c1cb9508b9a022302658b8ac044604cb18431c19e61122f838e2d1aef77156be0e05992a310d6991e0ed477a63f5f0703c021464c20e35e51e2d0937445b04ddda25084a623cd09376b72a129abb3c2a18c1c80780428c0223813e68e2f438c21c651bf60dfe038001e091c3c071e038405ee07d440f1645b701238b8d08b7603c62d6996bcedf7358b3093744470146813e68e2f438ca37ec0e000e1e038405ee0c1a08b6b02db02db808e2878c478b2232ca762257eb8d08b7605bb81e31b5983c5a14560a2e03c1183150ee371160ba37eee1d55830ebe0f6e2abe100a8703d803d5cc17adfb60f395f07b6c50a37b6d30a972a7216ccc563c24dd1616602f3019980d116d605b605b7016e0c10288e604ad03a6c1d9e077103b523bb91dd68a2e30479828a0d14160225857c1cc11460886f83829d8173c474323a396cbc2d845a47468d01a880d6206c40363037b8b6485b521db75f070837a39f91bf60e1747d95f07302f88fb16e44b68c196e82a5c134c5b451dbd0937433537c1cb6c48baf02ec0176819cc067407dd21f65b6e24412302b215a815ac0519302d972cd0cd08e574396237ec1bfc0e8703989818ca38c9bc005798b4a82f8231e8be0e0c360c790a762d9ba2e78b65e5b0abe0e0c4b062796aed16356b060802df07301ea312c189e106f473f239fd0e828dfb06ff0381c0e600734070318105116c04582d5da105116354702be0e08df45a52232ad1457c1cb9668e5746fd837eb01b410056c1cfa960802899621bb5ffdc0615f0702ea03bcad8856e2301657c1c0ee807d1b6c509376f839809912b423ec52e25fca849bb7c1cb6c48ebf03bc03e3c0952079c4247028b8119c5249430f05b09132c06e146e32371d0d140d1a068d835981aee0d8a06dd81ac41bdc0d762fb683ee9bffc8599277a02ddca3b2384b43d321269152e08f2be392c530fb309376f83828a80ad40ad62fe516d890ba80ebf03bc03c6c1f1e07d1025481e71091c5d714467149250c3c16c24623014640dc28dc643d321eb90d140d1a2daf01b401bb40df206cf17f540fb2dacc031902cb8bd56190abe0e059905bb94764b6e2049a4334ae1dd11e40c96029cd464849ba17c10cd4df0704ad08fb11c2e870e46fd8381c1cfc0e9603a5041bc6f12ff4a126e89df2fdb212b00a357ea2bf54854403ac01dc00f0c0f8703e401970bf58048ebf490b6e0315375b858597c1ed68424ddbe0e095a2f54076a849ba19a912bc054802a481d680ee407c407cd012a0150e5f0945cd17e110c3c5f3f2779018a81e5ec71245cd9506536868689434621a390d140d1a068f037681bdc06e4bd095f3e42cc97cfcba388b9b022317da80f44df720797a2338a83287aa6fa003e3958b2a5de43184d59adb79143c132c051907c722dd8212c0580a40d04006f8396b300c640f8e6fa003cbd32cc5ea52c2b218802d848bb70370a1b891b8c86e442f721a281a2e0d1a068f17a9c0da00dda035f036dc1bac06f206cf037b80d1c0f7643212e639165c0a6e068397a904cf60caa19b2040caf83dcaf851587aa87c5a2c2cbe720f2f4447b75b851701118be3488ce2f839506516ee0996277a147642d84849a43d121b851b8c8dc7447916d80b6bc0a9b0345034681a360d8a0358837b81aec5f1c1c3a8f66829c95deef8542338126cdf072a0ca26589de816c243d121b85b6ae068a04a5a36287168d76823090f76851bd42eae22dd1c84470f2a82f8219a917f605fe05ff0315818ae062c062d033b819de0762076301de81dec0f1f03e483e9c1f7e07e405f982fdcbdcc8b6b02db02db832b68fbb43ed228a8145c17b744470f3a8b6b97a801616065c2f68b40a10c3c545142cc97b69111c5b631e755ed845435ed785cf5d7184ef976e90a345d8105cd176287ddc2a1c174e08ce2a28a2658088c57ad42cc81878bd7e89df028d140a424200fbb562ca27ddbb4c8fc21e74dd716db785b09188c360c228781b851b8c8f4e4345034680c6406d006ed037c81b3c0642459703d792e16da1645dda564a70b23eca31422b5e3094277edb6c1560a8488aae063b9e8982620262813160abe02b017a510eb8077407c381f441f4e0fabb7375e5644ef97a0cbcec87700b8221a810d448d474345034681a3c0dda06e301be02d844e110f5507780b8221a810d448d474345034681a3c0dda06e301be02d844e110f5d5e6c476581df01df617044351234681b8c16c22bfcde5aaf2c85c110d4086a246a3a1a281a340d1e06ed037180df016c22bfc87f45190ece1107551660c174d36de11cc074e03bd5b9baf26a23980e9c077003bc01de80ef8076942a15a17849ba5c110d4086a143512351d0d140d17068d034781bb40df706e301be0bc50875a03b901f281f3404a80797a15080a34088b2f17a18786eb68ba72cd4172b47c755fe438ee170107c5a3e390f44c730b47b5e2243b083bcc0fc00fc72dc5079c8585811180802893745439784cbc188476047703bd80ed48496431501468174efe261d96079e431502e9c6e4ed02d6cd457f98200a24ddbc068897022603b181036094f2ec00ea6aefdb5fe5b350061e05d396d891e74d0291f774d2805d316e266dbd77d5173c0446b2df04462eb8a277c150c0b0b2ef7140a2ccd410050be0861e2edd22b7c0ae00fa603ea03eb8103c081f02fd02fe80a34599a42e8824dd164e8e574396239691cb6872e46fd837f80e0007020703838780e2c0e96071581c200e920e360bdc0480c2d4a89f74334b680c6e7a87ce45bb8fac408e289bf426001308148e06501b5509de849bb7674174e5db343f003f1c09536ab2bb3c85992d0a1768cb71e851a04cb140a4236a0fbb5204a27dd58b08dbb427001a2a572c17c10cd48c8f032401926e0dcdc9ed1cc17c10cd4da03269416b41191e0648067583edd3ff0051a05bb92ce91d1c874846fd81c001bf40e1eb4310b761e4d2395d1cb4be9446fd81c0009945059a38d0b4fb5710ba7028d0265808dcce1607072383d0e109025424d237ec1bfc0700070b01d22221c1005126edd2f430f174b1b4920b0b0b6121880188c06e146e32dcb90d140d1a02f1035981b140dbb035101ac41bdc0ba62bfd934a0ba9e5d454208812b81d960a871b7e2e2d1ba8d00e6080289374413025681df641a245438dc89b3328539aef7040142f83750515bf664e0be0866a4543974e5191e06480324833aedf0424dd0cd4db7f42ec82658a85238775b7e2e108b9e03dfa161650282e9483a980f3c0799b87f0937609fb6e44ba46894f05d3d334849bb747d129c0ba7a4d7093745d39506adcd424dd0cd4895e03ad01dc80f8807ca07cd012a012ac0cea2e6e03cbdb4920a87022302c2c174e5d07430f173b28dfc2c2c174e5cef07c5b73b4a52496c244cb01b851b8cb72e5b7e21a281a3405e22db0036280d620dee12d88e06c71688f765a7ed77b85db96dbc5efd73acb72304fe2d84a0b70370a37196e5c998503450346841d68d270697036ec0d440dee1ccb580b84ef82a181616062a0447172e5a05085d12d0183e2d6c7e59b3028d02ddcb9805cb302ca23e39374286de6ceaa345c0bb80df326b401e89160e0b06b39b3c992cd71687c0f548f7643d1350a87b342e9cb968363f2711150b6794572c9badc16e6daac1664b4285cac428d0265816ed6a0a1f1ca5de6d66135643d5410050be0882704cf0267c09a004d103a881da01e1e0f1e03c803c9c081c04462e2ea2c2c0a345c7668142187809f48e2f438ca37ec0e000e1e074b01c200e5017b8032e02a18240605d1049bb680c1e2c8b7709bb94ec408e2878044afa130811964cc042b621e31152d50fe0a84099604f9a38bd0e32871a46fd81c000e040e1e03840386cb8cc05d220c1062a05d3d45a85bb82dd81e2cb5e743c629779b4285acc26ac8782877f22658150e5765430f02e9cb8a88a6e19598f0a849b22e9caea696c24370a37196e5c868a068d036281b7606a206f702f7d97ed50b214540a2b051701e08091c0b0bb8790f3a03b501e72dbfc11181d540a872e19170d0b86a07b0b85b0fa6b853093744ad5c2983b901f101f340a8703d5170a50fc03b672d65879c854381ec0b3340401449bb707108ec08ee077b01da9132c0ba7270b049687af5b7f832e02a1cb7425be003cf22c2c174e062a0667aff301d1c874943a5237ec0e040e0706fd038781cb6070e2d240fdc0093487b943e0a23c80a6c5bf06dfb02f7917be8bba02ee02edcb3520fb75c348fbe86dda1a281bec502d5b93af86ad1dd6e5c17bc8bdf6dcab2f516ce0068a06c503768190c8d07033822edc9ce459776bb459c084ef96f0116165b9a45d3818782d8489eb031003118199ebfcc0370a37191d1c874a4345034681bf60e0706dd81a881bf40e1e038715fecb4903f7007dbb37050f72db7c0f830401638931fc10c3c0620062301b851b8cb72e45d38f6650d140d1a02f10ff301d1c874943a5236ec0d440dfb03810381caff60e5b038703edd0934d20f45bb820fc5954217c6f5489df238921878174ee2fa088d6e02827edb912dcaa67bc9c213ca2174c59d12784a1666c29d6db437953bfa150c062a2dc4ab1a90ba27bbe11160b0bb5a1099703a803b3c0f0c0788078d83c7c0f256dfe150f6d8a150e0ba722825b628370a37190d140d1a06b3036280d620deeaef75a2423a48fd42205c3a39a3ae1d261b76db429c215a516d2d16c2866b01561615424d9158e8520451fa326c11f75fda173d5162174e352d7f390d666dae0d6786bba1af10d140d170370837ac1bb6657e0d44cd6e2e030b2a42ca22bcad17417449748f26a173c47472d23a34680d4406c4036e037b8b49e5b216d56da74ada082b1d2d975dd223925b0a0aac5b394310031182d8497094370ab84ecdad5390b4e36c7214ed59ea0c7009c62c048a278557db2d856b02b5c86942e780dc8d45471eb09a62d38956980ce0863102ee0326c51ae57e40c830a972bbd82b1d126cda4f05eda342812fc15660aac5b14434501ac01bd606706bbdb6856cdac1a441ab60d772d31c40a866f83af81dde0f1a03e801f841e6e8a2e2d81241bd0e808700038802e9dfd6d6bb516d605b605b701f710fb0840145d382658b498da4b620914764b010845a072ba126511fe08de46fd821595fed6ba909880ba77f35109c46dda1b791b7c868a068b834680d1206b0035c81b841ace06bc06af05b08174e37ef03db214e4b5a20f4b677a113640fb096ae0fb90a97a8ed09df0543018a8b597685e0c64e57e126e85d4075f81de01e360f8f03e883f18095205d1b56305f06d142180111940e7f46ff597a82f8231e8a468180297e8a5de4318031781b76a3cc43455a38824716a74b5588a2b0f5d05566a3d08ce028d02658b5048b6b05bb02ddca4928fba43eca8fc158b286300319135643d7413101314098b055f01580158c1704435021a850d448d47428d01a281a2e0d1a068f037681bee0dc6037c16a0916d60b7605bb83ee90fb2d9a838ef040142f824204212c041446fd237ec1c5e0e5728e4a410d13ee8594461dd7eb82631691d2d522f6e0dc28dc646e3a1b910d140d1a068d834781ab60d6606bb81ac41aec068ea8ed5a6113dd57e90bf1040042788109009c8087642fc2105acd141b851b8c86e44345034681a3c0d2e035101a39ad2d1c49a0346d0eaff024da185431de7b1c17e2a0e80594482bda2eaa2c500f82a037788346472299e02232c1194162826f333db87070385c2062856909330519adf15466afbb059923feb95f9b8cda17849b32c8c126c86a006f5837d83696094b6ce08670aa20041482f8216040b0406006d1405a6c73f410050be08af3057911d9872d2fa510e0004ca038453b1872ba1cb91bf60e0706fd039f81c6d1d2e0e1150ae0c556686177735a63b0e1ad219ac0bbb03180804017bebb342bfe036ed0dbc868a068b8366c0dc206d10597017e1180e2cfe6c7e0bb71635a6eb01b7686de67b001a281a2e06a006a70366c1b5c06e106f5837d80d2806d1036c837ccb3d888f7057713888200224d90818d9dc033832fe0964a094b42ac0241cb382097f42fc222f80c040c07b32506301d9a017e1b31c8c07054f0153967ec36edb390868a05e3200c849bb4925094c04b0b0191f6448ee82bc809f8a9b616550dbb5618a1a2818f6060206cd81658f20c1561b8d437ad0df0868a068f0349c1a5c0dbb06a382f7917be8bbab01705dc064dcd6986c52363d0d140d1e03701bb4872ba1cb91bf60e0706fd50208dce093696eaa31ec0c601fbd433822f19b8d41938523414680ba21eef16354731849b23adc1dce252e1dd5664608028937423c02e981dbc8996a8530bfab31b0b2e167f0eba07d3165ec3ccc1770e47c10050be0857002b8815c81d740fa603ea03eb80bf5657e2e0886a246a3a34681a3c0dc6037c06d643b64222ecb7c31e80e68074476b10dda2717a3219a5aa3641437b2345c1b6ee63a080285f0456d02b7c0ae0057102b903adc1dce078803ea03eb80bf40bfa2cafa28ac7abc2a1c174c099603353652116d605b605b703e7d0f9c8592694a2395d0e58845a06fd837f80e720e9603989616019e48bbf169558ec430f0cacc0f78d90a2c8e03e7db268859917a13143d0c040c7b06dda7a250d140bc602ab01b841becdca20f9c8937433522c9d1cae872c472db43811bf60dfe038103a58713e073107458386c0e921203024d271cc0cd284b80329233f85a742c9d1cae8e5b46fd81c081cce0739074383a581c3607492c2c0480c0932866845c7831e816ed40ee157c05620b8221a850d448d17068d01af81b8c16c203cca1468164e8e57472da1cb91bf60702070383a581c360749071b0480c0932866844fba2418194c04e014bd587b03e7363712e089fd1435021a891a8e868a068d034781bb40dc6037c0321d36b23d5eb1b499ef8ab5066a6c60a33cc0bb80bdf42f722e6c0bc458c907cfa16e40b248e5746fd81ce41d2c227b0b9350262c59aafe1096050e0299a22c9d0c55616ab15a067046f5a1a281bb40c8746432316c0c6c58af02f721788b1640f9f696ac55a82dc816c53444164a176c0b77b143589f434503768190e8c86462d818e41a0e0f9f42f722ed80b7205924da005a4849b21a800d920d9b036a01b841bd60df602cb16230b1120f9f45e3018e4733a85ee45ad22ee8185672c217364dfb5b1f96f682dc81649a528872c472da12c01bfc07020da581cc41c3605ee4e3982ed85a5424dd0b324e102bfc940688c7a0bb72a069507c0bdc8f476c29a1788a3ba585a428c018a8164e8e57472d343811bf60700025302a981c960739074b01ca00b92920302b6219602ae41e6536871c4a179606580b93048e2c0801118126ed83d299a21298129c04a80254812c0099253dc0200a17c1b086540a456f815c2c0a410050be0899e026801e010a33536208008936447303b380ee00ee703bc01de80ef80406049f82658b05e4d83b05906322bfe1360c3bb41dd949042d82485f231780c600dda42fc360544850868a0637817b91a5406b006b581b50166e09fa05ad22d79185c4bf308c30bc64851513c07a3a146408b34386126e874e04a78111a99a413269ee424d99ebc252ea82e13e20802849a4ddea385d1c368af306fd81c081bf40e5b020a216082ca42d3d62cc2f7d8e542f7aafe85c120bb80bba0338215604a5c1a810d448d474345034681a3c0dda06e301be2b73c100523f217c209a80c5f04f7219051434282a0c700a1e0287017e109a80a0a49fe89ee849b22aa809c2568f2be2a1a280d120d6b035c835ec1bd65557451b1543d1abc8d1a036302b1d1536054e04a5a19c112ee063a144f0d5b06c503768ad2c27ba18b61906af768b6e281401118aee5507aa988579c2bd935ebd0b6c0faf47df01744088d10daaf588fbe42db140a0088c0ba6a81504462bd002e98a83c8b6b02db03ebd8824047269d882e9c08b1474aa05085b607a5351987ad55e5c1f6e576a422302e9e26cc17c10cd485ba2bbe2323c0c9057712bbf227f8116c044626dc22e9c6d1690d24707a1c211bfc0700071581c780e904dde0667215a0fce41ea1a8cc1ec2088d5dd6134c54661619a27ec0aac4bf00ce13f50a85f0a972a722c3385cd4e22871ba1c711bf607000707037fc5a8840c60f48d4660f590aab5867045908f304728200a17c1104e099e04cf8134009a20ece078701e240f1c0790079303c9c081c0ba72b3702658ae888a6b029c829b81e0e8f0a4223151dca92c548246fd8385c1d1c04995bd1d694849ba2338091c0a872b5b15b200f18d6f7022315cc5094c04b02b6d01e01a8d253dc45b703c598ee14ec6ae24572b078b22db8a668b6046be7093742dd15b94a940078043c135aa50aa8571f289414725ace811c614765496052723c290ca004e12a52a37ec1c2e56a8424ca356d120d5562152c056802b215bf9a8d2533445bb02db81e2cd555451d81548ae008dfb070b83a3809348a4a0cd354822ab40f0a83c0344a0adf00f1645b7137f299a416e89bb415802e0886a04351235190d140d1a068d8356c1acc0d7706ed01a300d7406b22b72569085b715164fe8d59dea33c24dd094c56da03c024164a8ec0f164783a11680900cf6e0cd484592b3922a980acc0a0f471da1c791bf60dfe072581c301d1e0668468701118093285300ab905b6281315af92e0886a043512351d0d140d1a068f4e1f849ba11188edc53344253012c0a9b053dc0f010aca0567014640f0487806b5481e310b6c0c760fe881118a8d255b0a669568ead210e17039103a38a39284994527228ec120c06502b4a03c29155404e12aaba27b90d140d8a06ed02b1d0a9d58f2126e866a6a29812256a341119f0a41386ae8559f10ac01704435021a891a8c868a068d0346c1ab60d6606bb81a300d7406b22a3b01118a8ee3c1e088c5469ab610b9e239e1590eb35c24dd1c76c1cc46fd8232d63642a9887088e3b5a05871e854382658a93b58e6aca404006b3206e58481484f844d3b10a8344a1a310d1c868a068d034781b140df206f701b90158e8aaf0338217700c620641433f218e1220c1538ac7809ee5205227180d18868e468d034781bdc06e40338217e10c740c5f8e690d5b46afa1a281a3606890350034fa39ac1350140e170b0c83048e2a9a01118aa88560444c502af80ac01704435021a850d448d4646a3a1a281a2e0d1a068d834781ab60d6606bb837681a5606b6034601ae81b8c06b2037c15855a8ee0f076a3b01e010a3353eaac108a3b2a3b1472513f40dfb2a4103c290f0484e10885813e1a82e14421e0ed495078535442ae855310ab2255b0299a22dac0b6c0b6e03c623c59abd654a02aaaa29390a4c8ccb02b6239390e50872946fd81c000e040e1e070d01c25af4424d9126e851903c121e01ab8a8dfb070f1520812be8f0a44bb1519809c20aaa2ae80252d15360ac746c521b190d140d1a034481ae41af60d5eab8d06a04350a1a890d140d17068d0356c0d7c068c035d028daa87c385ca3928499451d95254120c0f0a427082aa8aaae868a06ad8362813dc8ac7426a0153813fe0a9b050385c2e3b0424dd094c04b02a3b83c1dab3a851903c121e01a8cd51aa08008deb46f72ef310d140d1a023f0356c0d18d7baa9b0078069ee22db81e2cd3b1470721c251bf60702074b01ca4903c24dd152c0ace02b41560d094c04b00553025bc0972078059ed94f7116dc3c5aa6688b6b02db02db80f188f166aaaa28eca92a05520785355a11bf60e170747012650934878244830292809c20aaa066722b1d194c0d8a48a98a5e849ba19a91c3c0e27074b0257d19e488cb03c122f3c09c20aaa04c3a2b1d120c0d8a434501ae41af71db6126e8f0768e4a37ec1c3c548204afa3c29119607824238b51981c1e878046ff0da2d1c2c120a131c05b82389a6d0d0d12868c434721a281a340d1e06ed037b80dc80c864643a6d643c1415500ac80aca022302338a9dc85600b8221a810d4286a246a32351d0d140d17068d0346c1a3c0d5b06b3035dc1bb406b6035f01a300d740dc6035901be0a9f45509451d951f8146c0f0a6a87a13843c14100109f0af8e02962d470108f42be126e8f0768e4b51d81bf609fa070f1529512be8cf302ad019c11e14878242709f18849ba1298a8ee0f076a3b01e0108b211e6023922dac38ee0b760f1909376a6215349094c54770783b53600f008a970563a36291b1686c643450345c1a340689035801ae41ace06bc06af5476822c8479808e4937705b582dd9f51c24dda6688b6b02db01e31a98a51c946fd8387812be88cb02608701c238d51faa6142dbca8d337f2126ed33445b5816d80f18d4a00293229390ca00cca2a52a37ec1c1c0e170238a12650980105e470fa1c411bfc0700039301ce81cde055c45bd0160017961726126e866a470f03a586b28257e126e87225af68e46829c829b81e0e8f0a4223151dca92a8564a8fd09374335352091bf60e170391012650912095f470fa1c491bfc0e07039203a6814cc8cca032c8fd80527424dd1c3c0e47294b095f849ba156883b4895f4328038796c6e293a09014162080089a604f72bd0c13e4840c420b020aca85c8504451ba13844fdd184878542dbc37931dba116c283e155404e12dc709a6054b8a4682cc8d7940f008632054b8190956729705158f051aa0753606190f16c2453b120610dc89553372d0d0f032c866882f8219a917f605fe05ff0315818ae062c062d01d881d8c0ef6078f81f2417e60bf70cadcc58841f16c1aa1a150ec17bc9b4fa86b0dbb4cb301a281bd60df61f0d0670aa19093683188177144942f7d17bc8bba2d91106f416b09a6147f17120f550bba36913f1a08030aaa58670cb7024601265172ca0de1c2f093644bf015600bdc8bbb0ce10b9b9bfd0937458595064a81484a9a525093742545292a61184008200a39f90e828dfb07038395c1c0c179a0b250a9b3337093669aea1272823c24dd132c526b4253012c0a7b853f9269402a1c0be0b2f129fd22a980a32045929d853e983d44ee682cc93840a04e53e205438cbc4a7e28519a7df07a826c143c082f822a9808b253d145bb03ef820de44fe66e72ade5160c366e460d0600854383eed1e9c8b76028c811669e8c24d913fc19ef0b80907841296d01129b382a1ca6ba4d28a7950472438421c001c34049a424ca245e6f3410050be08c7a29dc22b7c0ae205fa289e01f39a6da845a0396237f80e620e8605a5a2d29177e31aea75289df028d14ec021ea53b1288dbf87822d201b82f8219a90c90064907dba116816ef4e720be0866a69bb2116816ee53894647819200c92064a03cf34e2ca72e33db66f3241b111fe0b07a0ab0ad60565033398c2407b043a521f051c0e04e10387140f46f4e1ee60a720a6e8bd9040168ec9104809348499446f223fc10ac041446fd238191bf60e07072b81d0420de0594482b88321f59c3edc0f34b2f108378ff2465660f6a5a7e94da07bd410050be08adf02b8144f02c942a5d5bd410050be0899e04cf813440f200f27054394d541e2cd027031904165176e4e2246ed2376da26017ba16ee045a29a683bf90a34047244f9a8a58384424dd8e26d33d02392cf6d1c1c8709595e825bc1bf607020783a3a580e520a97029ca1b8820022b288c240782478525c49155c0a6e0270d2b88200a17c1a524882704cf0267c09a2075103b403c3c1e3c079007938103817ec0996298d03c596bce8b76054394a510b000af66826a37ec3954166416ee52fe298a82a1e94cc24dd150e530d077f2146813e68e2f686e871aa389acacc7c280f0a43c6229b8a5aa8dda43450366c0da8059603c1231d809c34b82150e52994cf785c0483c25128296681e310c540efe6389b4b39a5aa8dda46eda1a281a2e0d9b036a035281be60596296fa2b288c2407824785231d809c20a6e1538504b8238a11c9116e044e165e218c40a9c05dc15fc280d433f4321d18be0c874643218c40c720c6f2e135295126d529442c014b0c1dfc851a04f9a11c91c5e8b4706fdbeb4820031c4da55e8aca230901e091e14971245370138415540dda6825a5bb413dc8ac743450211813fe0d6b0a21047245a381e097d68971246fd837690e140e17034501269093293a3035c835ec090489060785228ec14dc04e10555476d83c021464a2504dde091214caa26e807a0b0050e00b250401449bb49ad0822089702260226c1d8c0ecb04cb149f516ee08de470721c211bf60700073f0396820de50760be10ebb681381d7916ec08de470721c211bf607000733839f81cb43c9a42f8216000b248b66460b91558200a24dda4928826023b023b80958095a077b03bec132c092e470ba386d0e1c8dfb03810381c1cfc0e96072d81d28150e525245bbd24f8775b409c20df40c20be0bfb609018165120ae35950cd109374335346fd0bb005d902ed03e980fc00fc7033a02658a41607d945bb82a1c88244ef428ec81e990932c1e1a4610e7e46fd81cc00e853586080285f049d18245c1efcd21307dd3487808e484582907a10511bf60e06472b8381c0e82106fa0ed051a03ce21eb914dc0aaa0270831d82dda09ee48a6227fc563c2d3c98f48a6e28c087ae8200a37e80e721a9008294e10281383ee916ec0a87a40704015b0706eb82ca424d9176e05ee663d21600a3ba44b007bf229b8a3dc07a6482cb411d1bb48dde424e02aac0d140d1b0da5a3639317410050a3244b1423922328115e041446fd2f36d0be08c7a037f237f80e68074402d8a186031e44e8d09180e17506f05ca870ba386d1bf6070206fd039f81cb7102e080289374dea947300828912988170dfa600e837ec0e140e170241049a8200a37e81cce621e1bf4906746fdc1d6846505b2849ba19a9a2a687c403e503e6812ac0ce7067502658150e51af45bb82dd81f16d0271f1d040168c6012651c2e870c470da1c391bf60dfe03810381c1bf40e7e07458396c0e945196440d145dd15ac106f05952dda80cd2857a0ca5040142f821051160e059242ca2305c0c00861a030cc48b848b812301eecd177428d014641e5e87a243d5229b883c204e1055505bb42e2489ee4563a376909a809ff034547218200a17c1a2be8b0602c003e39a04e0f8b68b2810511bf48e0646fd8381c1cae07410300241bc82bc17c1212cd111422c0182823a011ca0802d15846fd837e81cfc0414483790968200a395ca0a805944b3104148200a24dd0be08996289c22b7c0ae00572289e016491cae8e5a6870237ec0e000569070f01ce40e10047144afa26180914172a16ee0b7603e73409c7cfd448684bc2f7d9ac60bbe0643a321948480c5f2243068a068b86d2d1b3606d106f981538165c9596126e8e0e4384237ec0e000e1e070d1c29a85594300a232511b66e9a18a83cf43edca09e1e6a13be47136880a16380b000b07058d1443e856411607db411ca08008fbe6882a20a8a15e884605439438038ca8c760f610401682401051a18237ea0802893742f8219a9a1c48a6b197894380a1c68b7702c92305c15e65048024ca385d1bf60dfa0705838780e2c0739020a2257d08c8085e430d0180113b486498c6f0fb765fb50d8a1b34dc508e50937472ba396d1bf60702070f0386ce14c2a1e27f410010be0866a4324019241f6e8b772861a20a815e650af42c93147008480e5b43d421c08a07a0e1b03dca2a1dbd3d412089008a87248b040142cc9409ca1588fbe42c002dd8a09a8dfb03850385c1cae0a871bd3812690b24883f090504004206246f843b42a1d97ec10050be0866a462b82fcc9a508599281383eed0b000b761ecfa37ec1c2e072a072b81649150e049a441f8af682f8219a9a1228c5726943409df19417c10cd4d078464781920a0fe0fb745bb81005150e0ccf683a03a390b288b2a46fd82c1c15e6aff60b32502707df2160079348b7628270e5785438cbc68334415c41a61652126e8e57472d2396d37aa8dfb038001c0837800e1e03840386c11bc99b612bf05f0627f2834d89fccdce4f778ca1456f28e17464f837ec5ab48b8e839d08ae239b054002a88d83c24d437ee240410051c1c0e570239210782c941509fc5c37ec1cbc0b2f7d69040060f086f249f9c245e6b6c24d92e02105943190252d1bb485de022a01a2883c4d7a683c209a613dd063c0b6316a54717a1c650e348dfb038001c081c3c0708070d9060877728fb13776f26a0be08bff077d83ef90a353596173d403e0b3318f60d12868c434721a281a340d1e9dc90e7e071b010050be089f75f1b84fc8344a1a310d1c868a068d034781bb40dee03724e0986c5267b46c7504e09c444e2027dea67bc2e020bdf45ef2178837924fc127e2134a09f804fc544ef93f880a34062a27fba22386c7e0c86431b4c82a63d022389fe48f0f03e24fe08200a17c19fc64fe0456f815c00f9c8f9f42dd02c991cb4be9443800132808b447369f841e0a111c3ef79ac14c7a27e9a3e681f1c8a860447018a8956cbc9907bb229bc6ce04cc60f55088e0543018a8909c09364dda266380d14094b46c5025f80ba24ab165a92c32a7b8cfc38d81b634879521772668cfd45c5d424d9178e4f6412974e18269413ec89f684f71075301e510ed40efe9ee509df028d4fa78200a17c115be057002b883ae81dd407c407d301f399efa3d1e9f4a0ea79f0b040142f833e51133c099f026803c59111c062a0543022d813eca29d438ca2b3c0e00070826ef4f7f5b1f86c009eca0c87464321db10c704f8905efa17727b8436ed9812868a031713ec83d301e880f500ed603c013d9673253dd10f113ca20a3208b605bb93dd5111c062a05932f1b6777d3dc43ccd3dc90ea13ca20a333d763759334a17bcb641468381bd90df08d17068f037581a8e0c776675cd4da6e61ba1849b2127009603f49964b0dbb576acc02825f4ee1820033ca10998099a04cd81e181e360f1f03c901e299e564f4c44ef8e2fc132c303405d34e0783bf304fd13dc885f055d814e414dc0f0643c2215400cd48996045b01e0522988c76078ba43491c1c8e0f4384a37ec1bfc0702071b83a580e3c0729027f0480c0a14856c431a3f6c85358150813dc1dfa174c0401449bb06889e1288970226022681036094f0753a2a1c9e32885f2389b7ab9b1f8321d18b60996028c811b91c1e870846ff01c001c2c071e070d014290934855009054efc277023c781f4c07e007e381e990fb2cef4442f91c4dbd64d8fc9dea321a1e1e07c403e503e681f1687a267794ef4a70e4ede84cb014662c6c217c8e26088b1e5f04724707a37f80e620b4b45a52316c176c2007190f07a444cb4dd386ed037b80dc871de9ccc10021616363f9d674eb1449b2177017744ec41b20a19c11b768dbf66e6130241a0e068403450346c7a0e0689069501a801a9c069927232252d6dfa097f422e4e608200224d91bd686f84345034781a4e0d2e06dd8351c17bcb65c67390252d9c8c84be020b16c3854393ab89d5e4e749c8d4e749cff0bb602ee02ee8126c8937674ea37ad0df0868a068f036ec1a8e4e7204a5b391912ec08f29d234e73274d223ca723424d9126e8c865b20a36ed0d1406a004a5a25d8132c0446024d2385d0e188dfb06ff038781c4c095f674122b38154c04b919ed87a49811812e908b41e9217bea00706dda1b79190e868a068b837ac0db24e5b1b563533a7340f41c17be8bde45dd06d2d0b78868a06d7a37681a3436f6190d05dc1e838bdf823431cb0234c1e510f488f4a5fa54906820021031118c8416020c046a82002177017bea00706dda1b791b7c8c87464321a281a2e0d1a0317019e80dc206c8036c81b306d908b87420b0578a717a1a281bd64e3b42ee02f7d400e06de4643a345c0cf4b69e9c6e8dde5003a346db1cc321d190cb641436f2d4d51a2e0c0b0605400c836c037689c528c8742ee019e85c541b600dd00dda0643a319918140c0b17170bb727080bdf829e4d6c86ed037180df071de17364e1466fdac355fb7c6c007ea338521c2ec72e7f130b9b26ff0d92e6fdd3734643c36ed1b7e868a068d81b841bd60dde0643ad8186434fe287f120499424d21005126e848a048b87bbd97142edc400ed87613bf377217bc8bdf42ee02ee88e369b4b43450365c0dd00dda0643a321918ccb64142f88302c0dec8589468b82d5c0d94fdca0802893742392419c1c1c841446fd823fd636410059b8617c28e248b9b23b721a250d18cbef4345034681b76dbda16160b77269402a1c65fb36f23ddede1a36b2321a1b768dbf43450346c0dc20deb06ef1c778384241c02c941830107c26fa0c484d2826dc02ddc150e32f10f778839d3776de1a9ae61ea2098805620b8221a810d4286a246a3a1a281a2e0d1a068f0356c1bb40df206fb81a301b8c06f826cb21878190c8c874b7b06d649b38885f26b80f2a83d622c2c16ee4d2803d8135c479f5362138eea1054b6102a1c088c20b5428c81e511e54b7051b8621909178c65da9b02079e079b23ce8088c0a8702c044fe8b6103219190e96f60dac935c110be351c2694135d01f6e07a4626c8faf879f21464150e82d60a33107213e4b57a331f343b2d85048a89514718638fad9c0f7241539b8a415380c62201251d9054204cb3f7386ef25aa9019c31ac2d241005126e88ee023c0174437703d901ddd0dbb46dfa1a281a3606e106f58d9d91bbc06704613018e872de17e2173c0bde65fc019c11bd686f646f7237bd0d140d17068d0346c0d800d8a036c037680d6c06be06db81bc81b5e06b206432321d13f40636031c031d82e168c5e0605830289a0289df028d134a0111d34920be0866a45fd833ba22ec1001126c8bca5b5b8d47819544c7a2592816f0909c4c8204bd01441171684e00479023dc08f8040c454f93308158e8a6b1b53027dd0e308dfe07231319d126e866a4547815240f44b6731ecd0936666901e691e6c8f2f03cf03ce80f288efe03cc81da81d4c079c05bb81464331c094b648ea174410be3e2c4535bfa083151334876ce3ef71f7b03cbc0f3c0f3a03ca23bf80f3205190837a39f90e80874146fd81c001c0e0e0e0388038182f702d4409bbc8778dcb4712a664133190c3c171246ed21a281bd60670431d4b2285cf8e3b260542e7898c64b2505dbccbf85378272c52f43c3dda8c1001126cb6e70d80019092e24bb34031b018e818ec170b433821884180e0c460603018101bd686f646f721be10d140d17068d034781a4e0d66036c036ec0d2006be0365036dc0de40daf06a382f79195405bc04a5adadc15f60b8b44bd023dc08f808ab02062282d141c8a1a0f03010a998aa085f263d1316098f04c82263a321383cf41005126e844c044d81d7916ec058002e89a7c83ce2146a41dc1005126e841202564c53a63823c3c0f884ab91e5f4c670795a1e691e6c8efe03cc82ddc0b0005d179b94c6542e8bb51828d12ace558c24d918be170b25e9b3145155c0aaf033821be11a3c0d47952d05f0433522fee22ec29f8150c1e5a0ed4851a966b4c22262402f796e5c0dbb4cf7a17e10d143d17986d4c440b808321997f080960800cc3665fc22f180d4286a2468b834681a5606b606e3017e1184c4c23144f0400433825c250dec8def437c21848184c0d17068d834781a5606b606d5037dc1b3e0d470513b2a64108c118a126c849c260921a281b760dda05ef25c49097c05e4033825c250dec8c26068b81ad8513c1b841bd60df60da5817e10ce08bde5b8d19ef9b73971286dda36fd0d140d1b06f58377897e419c21b768dbe46dfa1a281a340d1b034481a780d321b03953f093642f24a96849b22ef9acc416656b342abc288c28ac0c74321a0a2cdc36126c8689468b21a310d140d17068d0365c1b7606e806ed01b280d440dee05efa2f790c80867c033821790178c094b42ef031990be20c0b1fb905899b383689a549229ac0ac20abb055f829d80a78053a053792c7817be8bde45db017889786861e964505f0433532ed517f605fe05ff033b819de0ec6077b03c7c1f4e4b781635b719a5d183cbc1dfc079e03cc81da81d4c079c0795a174437702c6b079b21e6972dc058002dcbcdc8b4d3867a5cea3c3c1e3c0f2702e882239da8c1005126ecb86420801044112e089b025703b2c1d5c8cb702e88db9c37702c6b032121d791d768c5b02c0016e43dea9b080b4d0937433532d4d12bc0a8f02a4015240ee40f8703e203e681eec8f6665bbb2c865a7c17c1196e05d125ada19446dce1bb80dda2b1ac190c864247c721a281f16860202c001b980b720c4a4f7aa307c1bf60600472b81d050b288e0707032c6a9d9da333d1d1c8dfb06fd0391c1cfc3f7514cd051a96871eef1e720dfb5cbacdb9c3768ac6b0cc7032190d140d2706b30365c41d6c78c1b8c38ec844712cd4967c8fa607d74ab3a59ca1f050f72bbd902e8bd99a59ba6ee241dd2c910ba2f392080289374413023b811de095a077d83b791db685f042e8832dc8aa0223811248da4429a52c8c49b4fdb9cbac1271fcecdb9c6434d971187e06228f210dbb46df236fd0d140d1a068d81a801ad60d9b036a01b841bec06cc06e783778190c8642430f0180896108bea23c60c4a820032c0d1334099b028887818200a17c171d805f8460f81848184c4a99257292b71133c075103b403c3c1e3c0efe444701e312d4a851a05bb038bd0e328dfb0380038780e1017b80238a5f003c1417c10cd48bfb0677033bc76ae863203180d9d87af41005126ecaaf2566a23b808f0076a4777222381dbc85d1065b816007934ac7e172f4abe079781e780f32079c0795a1e591e6c85d1065b8e5b87934bb53072da7a99fe7c1468111c484e255aa1f101eec8f8e5e4c81745e4d52ac91f4c05d17887483b24830fdb87b5c1005126e8411044b8113012b604ae076583a990ebc8eae428d0223816ec05d1108d08df8200224d972d2396d42352e5904a5c24d9952a8bc71fce894b85ad2dc683f82165a8ed447cd24039243494f48997078781e241e3c079007939206092068efe44471260d1b7c8d1a034f01251931205d10543018a9da8d29650c3c0c864320228ac145e055e2538a18aa489529b81eac498392070dbb46df21a281a340d2a06cd81b500dc20df6034f0125192d80f5602003240d92de059602d722d7908500bc7905f0400446712781941c8ada056d815b815bc0bef03ae01dd01f0e07d107d383eac1014080f250f81e61111c4a354ddc236ed1b7c868a068d034a80da8069e05ad216b909288bc723c7af1f91457253a1f3cca1946dda1b791b7c868a068b834680d2806d1034f024a90928847c047b03d9d200aca1d053f812101f36c7911eef0a2e06238c8685db81681167e86321155093645efa2f799408092a424a31c5112f432c44683017086634100193ec0bde64c19240d133404ce04071280c09289bb91a75093644bd024d9331c094b4350b1cad0d42b2c4468b834181a1406be14b5040046dda36f90d140d1a0350035ac0dc2069e04952125193d0899a04cdc797885a1240d8fe2864043323201518140ca70bf109374335326f90a90054903ad01dc80f0c0f8703e201f281f3448182481a3cbd9306888e0543036f91a34069e024a2241893120f76465b8299d1c8e872446fd837f81c5e06fe073fbc1a82003261d13be051a04471266d15b4056e056f01d700ee807d107d383eac17cc0bea24cea36ed1b7c868a068d034a80da8069e06e78125118940c864515925b00b5c0f9e45bb491da48306ee07cf526110ea00ecf03c403c6c1e3e079205f382fac931e498324830f1786df234681b9e0c4a0643228ac3c0c1210121520be9224496a03cc11fee481c2f7d17bc8bc705e3071b50d140d3a024a31c510d428d4646a3b1f801a2e0d1b068f034ac1b540d9f037c47ec862f11ff53fe617e20800884b8f1f0400449b228b890308642456d015b815bc075c03ba01f441f4e0fab0407924f41f3c9bb846dda36f9929c068a068d034dc0da8069e02d72125112ee243e1b768dbe437021a281a340d1e069501b501bd6069e06c7816b916b4b973024a22b1d15551e3e16ec493356a2217443dde854107b3b20fd08f8367d1b7d491d456b015a40a320f5647a3218c81f3685d11e4d2395d1cb68dfb03810e19c0e920f67433422698196e04f642708f778200a16000ba23c9a6258112a91cae84ca06fd8d8388fda11ca080084cc04cd01df9145c13da1ab68d5e46afa1a281a340d1b03504778854301468111cfd66080285f0640c1209491e6899e04cf83bf9111c078c4543018a80ba2051a1e4d2a6d84f9c17c19190875a03b901f100f940f9a0797a3e39150c062a02e881468111c0b761e4d2395d1cb6872e5e4c837ec0e040e0706fd01c581cfc0749071b0f8ec09f889f743d121ea90a2c171243212180847988c1f04ef218016c1c860e3d2348ad4515015a4190c8642430f123010a341e720a32051a03ca21e781e740799079b218c816ec058002e8921d80f348594472ba37ec7ebe3867241f8f2b8200a24dd0be0c898456f815c01d740eea07d301e65111c0f9f43150174416ec0b275f4a2fd7c094c04ca1635b73d8200a24dd907648864477011e00ed4bef70777222380ba205801e4d2395d1bf63f5f039c85ad05ef521c00f3c0f3a075303cd916ec058002e8921cc90ec44b022552132821a43f5f1635879a9e8ca150490823cae0c3c0c8645158f2a831501005126e888e242712189112e044c076301d7916ec05d102c0112c046fc17c10cd4c845462b0315c0c580fbb45bb017440b0017b70d3e2f3b10fb488b702f103d7917bc8a2b2420200082f8219a9191e064807df22a180ba20ccf5067bc9a85430fdb87eb20f6b5fafc83f831906428dda211f00d140d3a125509374335217600bb407e0033a03ee90f38be5c1db381744111cf8a60800893646dda36f90d140d1a034481a800d3c190e0819481646dda1a280dc20deb085a11fc50c8086644605019e80bf08ca70ce147f063fd372e85efa2f798fc2480c238a234e90d1406e10e36a341a3f8c1a8965888d1a06830371a3f8c37995dab1dda1b768dbe4345034681bd60de70338219e9010c90a90c60ff0a7ebe6ee2145c47f04d2c01b851b8c868a068d034e80d451c522168331e13be0a2e0b61471284572bfd820022f184854067042cb019f00b5c86424425828ac145e11868f4a24da080086a04350a351d0d140d17068f034e81b7606ca037c0125117be8428057f215f90c240bc60ee98640820031ec10d4086a1435121a281a2e0d1a069d0365c1b7606ca0346024a90928c78c05efb1ed871d8058c458ba20dc085010320800880e05f586ee015fe05c10b15040063be11e308f1a899a04cd91e818f4eb67b3537093644a5afe8112f4068a024a2d9e034f42f79686c8dbb46df21a281a340d6b034f024a911ec093644a5afd5012ee05140f03051a7ed70a2f72a5093644bb8461a3c4c77d820022b6c0adc162a71d8058c4643219010a2c0c0b1faf82f7d8e288b3b033e0d4bc69dcfd7c5ef41b311b348d1a068d836f81a7d1d861bce8dea468d034781b7c0d3f8ec310717935169a1bf5351c8ed90a360a590b6f0312471386ed21bb91bbc868a068d0346c0d40069e06df91c505ef41001126c864146ed2376d0ddc868a068b834680d1206a006b58359c1abc094b45570289908bc040c44d38ba8c505c27dd7eea13f21bf4bf4e1bff0dbb5fafa1a280d126e5a1acc8d6743450345c0d1206a0069dc73586ed21bb90d140d1a034481a800d3c1b966cbd064146ed31c943774df7dfc3c383941348dfb073f2c0c84158456868bbcda849b22eec0bbc170942f2094b8345034680d121b967f5106e10907114ea38c233586de4b528400f364b05ef2dad0da5cda213752350d5e5335419c5b893684ef824d9827e8b9a2380225280a88075903b883c2c1e1c0f8607c781f241f2e066c066d9006d14d7003a82de46f142ea01d801de4078e03e401f481f7e07e2084e26961150e05391fe487b6849ba19a9864c469c42ec017640bb4067803b083bcc1e3c0fa603f003f1c173c0a87049b31ac41edc853921c7069608718094b629e81f658d840f7e455590da0777085e422a083219088c0636031c83ee90b72058002d8a399d0e688dfb06ff0395c1cfed40609180cb705cb21ce50e748e7746fd837f81c0e0e17037f01c801c94199e028e0ff1115961266147641ff449b229b834b0440621c60252d1556453d21b4010015ff209f2427c21390138e353e43030135883c8321e877e45484535814e414dc461f42cc918f48c62468c1a7ea3dfc0f820ede075701ef1fe4c10058d028410020883b181d96075e44cb01230196e330a5efb0401449bb19e5104c0476047703bd81df7160a080285f06320319288cb4857002b901f501f5c09374246032dc8c6e8739439d239dd1bf60dfe07038385c1d1c0e1f074b83928125e920302400333912be852402ad3fc4865b919388ab6c5b345bd21cd90e708dfb03810385c0e02199e274705f04335219248b663efa15ae0acb1627238791c3e8dfb06ff03a380e48073a8c7907b403dc83dbe2ac45aba287c10050be0c63642b8015c809185ad609180cb71fe2304dd0a48333a126e866a42a4015240eb4077203e201f281f35022a196e3fc44723a1c911bf60dfe0747039fc20de19a2126c89374335317552e02094b44bb118410a90054907bb22658088c3fc4501513a38200a24dd8c048897022603aed1d5c8996022302ddc11bc87084380038689d1c1005126ec58804cb02c2c088c45ec4200a24dd0be08adf02b801f390f688b7702c92395d1cb68dfb0381038781c36cada0be0866a62ec2323c0c900fb743e0a1ee52d0c8b77195e8245809328e174387237ec1c0e0e1e03a5107548434ed5c7f9242ad0f63093662cc8252d0d4086a246a3a1a281a340d1e06dd837681b8c06f806432321d38ee0636062d86d648b3e41a2075511568161605f04335316a5191e0648032481f050f728fbe5fe6012300b000b97439ca1ce91bf60dfe070b81bf8333cde9e0be0866a62ac3156d0c580c5a05f982fdc0ce434f90fb5459c02f72341d876419f00ce0863a0f55097622c5a1d680ee407c403e503e680f448f8b44cb01464088c137745bbc4128200a24dd8afc8826023b023b81dec0efb076f22658125e8e174b14b2dd8200b15b508220ec6076583a9d1d768eab44cb01464088c13774707a1c211bfc070003a442d5858591568132c044622b10ed5c8aca3fc91e7f05191fe4910d87b543edd0f5087b9445b02ddc0a3232bd08e50fbb8ab1040162a585f09fe483dad0f628cb702c011410091842ac89fd0e474392237ec1bfc0e8e85ab0adf02b8114747a3c24d934b0440621c60252d12ec452a87d706ee6287234681356ccea0b32450f229c0ccc919ad1246080085f11abf21a280d120d9b0597114690bd445031ddc215608a1c0c6e190d040142f822c2c89d68adf02b803ae81dd407c4228ea16648a1e43fb1eaf07ce428c81119f58c17b93696c14a4318034686bd28d5e04f9213e1083209ca08190b4f4bbd0dda43772ce110d140d1a0637037d81abc0d0b430b04f88543ac40866b019f019f63fb109030c8782f82cbc420de1eef1bc32385d1c36870e55bca37ec0e040e07074b0396c0e9412030593a19a1183683520a32447a42cc9138d89c88b4f21fd87aa96518f8e8223112f889bac49445a790fec3d85135d88f68b4f21fd876c84cb02a1d84fc1005126ec4cd444b811301134089b225322dd8132d1296132c048e05438c27c65e22ca308379124d65660bb71abf23ded0bdc868a21b41b4b82f822fec1dec0b9e05db817b9132c0a8702f1017904e303bb861b40f7f8238a38390e108dfb0380039f81cb4d4067d283e9e0b290401481489379651875e8238238391c1e8dfb06ff0399c0e3c3eb94269027c91abca4c1068d01d790ddc05801c598c8696518fbe9abb0ccc90ab005e419bd817e1674016f00dc3040142f4837e81c160739073d81051122e05cc442f223282f4410051bf40739020a2245c5cbcb11c777506880802893742f8219a988be8c8f0324019d81d960fb745bb82658088c0a8708338da2d26eebea94384237ec0e000e1e070d0257d093288ff5c49066a622e233bddabc1005126ec441444b811301134095b040d8253c1d768b7704cb02a1c6d16847047072383d0e108dfb06ff01c001c2c071e03a40fae57fa48a4b0905443b47c5a2ddc132c04462209137784cb01118150e309f221aa2dde20e43ebd178e05ee5fe48cbc40bb8106f1ddc2cacc0ab006390643237690ddc868a068d01a241a9c06c906cd81b501abc2417121682bf8eed5104826ee97b8470f21c411bf60700072b837fc0e81102e1c1c870846fd81c001bf40e7e072d041bd073c27c909f089ab04d51559a0f0865d113e4868a026a037686afc0c864643a41640c630f5e155c43f11ddc2cdec0c740c8646ed2ce110d1409c66ced0cd619aa2ccc91a3409c606af04f8824710f841e8e07a807a703a9c0f440ed604cb02a1e1ead078432e889f24345013501bb4357e0643241646aec17094342333982f8219a9588032f1083787bbc6566378643d02385d0e1cab7961b4037ec1c0e3bb8474b01d280d0212031bc3866892ef0f4a8200a17c1104e099e0268013440ea20768078781e401e4e040e0543824d987060f07429c86960132c438e03c030e301296897621d2a37ee1cb424dd1c3c095f455310e110e3c8dfe0707811180a321377022c811c91e2c8b766b4d070a070b838ec088c0519024d2fae538e6120a134c41e113e506a046a3a1a281a3c0dda037c0321982fc321e0a330e0a14770e0608b2283e091c43514246012281e148a6e0d2c10de112570d56126e866a61ae0257d1c3c871246fd8381c0e440e9a21b40eee10d020cf2432801548527424d96aec85dc02720d5f90bdc84f84345035790d400d1a20a5094b82a8812000a4c8e4646ff01c30088c126a159e2c4e42932d8dc70f426588698855102400bd4029350cc5126c8937433523298196e06580785229b85efc8dfb070f03a5812be8cf244bb033cc1296bbb84350a1a890aac0d17068d01a700d7c06ba6a3b2f7e46fd81cd80e7241ce45bd02e5d0ca00552127d90c15d9dc1005126c85f0424e012c0838c8a6b029c829b8177441ff21822209c133e04d103a881da01e1e0790079383c1d1e14be9f4246032dc1bf60534470b83a380e488e4a46ff0381e04ec2c7824cc1005126ec2f64413011d811dc04ac077b03bec1db689960497a385d2c52de6e0802893742f830b490ae00572075d01f100fa80fae03da21ef109180cb705cba1ce50e748e7746fd837f81c0e0e1707470387c1d2e0e4a04afab1382406055a0497a33390a48299e1cfe0e970837b7ad849ba17c10cd4c2b64647819200c92064a033b03b2c0f7287c15de1aff30091842ba46ff01bf81c3e199e04afadde10ab43fc61c2f070c039d0de9d163c2e5e854834fd47b303dbc1d562c40065b81230855832fd65670acb16272387d0e208dfe038001c900e42c8ca126e866a6147a15200a92075a03e503dd97f88848c0723a1c911bf60dfe070b83a380dfc0e7f0ccf041bc83ca12660be0c2564328909911d8c0bf707bfa32dc0918427f45658b1391c3ec13746ff014921345099c1e9c85502139a37ec0e2c0736039c8ed1916f40b97458389db870b838ec83a6849942920292c333c9015437f22b281bfc072414cf19ef02f7217897c14ff251d5c8cb70246109711bf60e1704cb2f7d82f821cd80e720e7e05bd0834c5cbc1005126e85f04335217a484588897044d83b1809540eae465b812307f9e8e8e4747a37ec1bfc0736039c839ec1cfc25aa4398839e816f40b9742f102c180b0005ee430021d790bd099660b57019c41d4e8ebb42f08319c15e42d3a0be0866a42f48ff2518ac062c033903dfd196e048c1fe610830125ec1d4438621c391bf60dfe070381cd80e720731073d01d2816f40b9742f08333d2d660b1a02c7016903ed410050902420146fd837e80e6c07391f4fa105116f4042e172f0e17022337a7849ba19a90bb005d903b083bcc1e3c0fa603f003f1c1edc8f7e465b81230172c8739439d237ec1bfc0e17074701bf81cfe199e1bae241bc15aede860818b0d41bb50d9b165d0d5b46af21a281a3406e106f581bb8b7b424dd0cd4855a055b2d46874702b586674385c126e892f424d212242050667a126ebfb40cd50e3b438f237ec1bfc0e1e0707bda08d2c01238419c893642f51066d19ac0d070685032191bb48ddb4377237790d140d17068d0346c1b5c197406ab01b640de00d5e06c7016f013e48ac742a6012c80b9c41a443040303c2e34c1d8193c171a08028937423b03bad1dac8a87028cb68b9ddc2d5d96afc868a034481a801b0c0db606f59062c190c8c2a027c235791a3406c682e90ddb4377237791a2e0d1a068d835281abc0d8e04f9213e10ce08a9e6a910d5b1abf027c90c0c4175466b01a101a0e33a06a8f355d0ce106e10e3b905c0731c17ba732024da08008997026602668099c0750076781e180f100f1a078d83c7c0f2409ef46ada1ab91abc868a068b834680d400deb035e036f80ddc0c86449b22a1c828e094b5fe483c190a72414a02f7216f816f6148a126c9b4b44bf335485dd017b97f920d070783219c10a7208fb4bcb040060982133013340f0b078d027bd7f8300e21c3c871046fd81c001c2e0dff0ccf04989fea82a1c80f60ba62093217500f1c07c803e901f8a031d04810a880f0e07c303e3c1f2f00be126e85f043352fff50a720a6e207da17600bb20761078f03e980fc00fc707b723df9196e048c05cb21ce50e748e7746fd837f81c0e0e17074701bf81cfe0e4a207322b5c15960cce5bd0a29a90ca2cc320802c0f84413c0e3849ba19a981ca407842a4015240eb407c407bb2ff1109180e474392237ec1bfc0e17037f02658716412660be08bff049ba19a9091c40cf42ea017600bb20761078f03e3c0fc00fc71ffea29b81efc8cb7024602e590e72c0840e7505f04335302dd191e06480324819d81d960f9703f10ff307ffa8a6e03e0a12306db28bb702ee0ffdc17bc85e205cb21118248a1ce6080285f0604aa267c09a20751078703c3c0f1c07901ffea14e414dc0f074785232dc091805344723a1c911c948dfb06ff0381c1c2e0e8e070f839b81d2e0e7716270deb509328b1e65f7093743353018d0a88054802a481d680f9007ca1ffea29b81eec8cb702460ff111c8e872446fd837f81c2e0e8e037f039fc333c106f0f7c049983b883bc86d4cfff6080285f06031a15c00ae40eba07c301f487ffa8a6e03de232dc09180b97439ca1ce91bf60dfe070b8387c589cbdf6091c405943b003efc21389a58429c829b80f6cc0280f7d093660178fff50a720a6e05858db65176e05dc1ffb82f790bc41b4b434503768190cb641437c234781a8e094b45e3900e476ae3fc91a7ea3dad196e048c1620026587f58cace7f6e3aba1ab68d5e4345034681b7c06ee05efa2f7972d4321e126c8a8b03ac81f240942066c066dc00fa00e866786fde906f473f21d011bf60700070b81c40589cfdc21c0c96616f6b26ce46c521b191b1c868a068d0346c0dc2334206af037786af817e2801685391fe487b2836c8b8b9367269601b148d8e45efa2f790d140d1b05db836d81bbc335045e5231bc6434696017be8bde5b380eee17f726d2e08008dbb436f236f91b7e9a584cb301a281a2e0d1a068d814e414dc35354356036b81bd60d36036c835781bbc05f102de019c1190c8c87431d030280c0c0c0b04f7a2e2d09d4840211fd0936424f024f9fe3c39f81d2c106f24230cce4667a1a2171742b5c589c9ff5199d2c401a96b7ef85dd36d986fd8391c196e048c14cf35411b770d5b46af21a281a340deb06df01bb8732c321a0d140d07219309965f05106f42231152870f03a586fdc96aa1574343406432d3cc643cb139978c41bd0b000e7f4f7905cc820021a781abc092a424a227c909f088365ec50936469d036eccd3cedc5fcc419a97f2e05f05bca066a82583e7b856b8b1391c3c871246fd8381c1d1c0e9a0334a19a10cb01eda47ad32f121b532f158190e1748e73f84997887bbc6f0c85f0470ba386d0e1cab7946fd81c081c0e0e96038d01d28240604fc44fbad90833441005251a17c216ec67de0800884a15ff33b70803361e080105d11bdab7ed855b0cf282f82fd407ecc16a55b1b09f78717a1c651bf60700070f01c2100d41548679436ed1b7c868a068d01a240d40d9fa0ba20b7602c00f2697932fa4e126c897e025e343689048400873f21d011bf60700070701c4100d42dddf94410017e3089970266026680ea00ecf03c301e201e360f1f03c90fcb00f1485de1f9b0fcdc0c541dfa14ec27ba1ab68d5e526081a281a340db606df01bb80bdcb98e190d0b771f9401df914ecf48a0802851a0447043691cfc874043a0a37ec0e000e07070701c401c0c17b8023924219f52424dd0be0bd04453b0ed9c7dec3ef71f7aa2ddc0c540c4b062783cbc0f3c0f3a077f01e640c008e7e43a021d051bf607000703838380e200e0604afa5ee05a883ebf03ca267bccc7418a83b5418a8753424dd0be0862a06258313c1e5e079e079d03bf80f320600473f239fd0e80874146fd837f80e000e07070701cd00e200e5f07030257d2f702d447dad0e0e4bcca37ec1cbc1662165e079a42ef0fb392d5c0f3645bb01601ec942f7d7d9007945f5fa2dd87cb63cda20b284540319037696bd2868a03448366c48fc2cba080285190239211c5115e046408290a0f4b8ca2a5818b63d87190f3d95126f05f05ac7060085bb816491cae8e5a46fd81c001c3c070840390e0e074704ddd15ae333a08e48458082935e71e2d08b609bba2b3c507cef5c49bc24dd20de8e7e43a0237ec0e000e0e03880cf311196257e7bc624de080285f042ca2395d1cb48e5b4397237ec0e0007020703838780e2c0e96038401d241c6c17b80901811c513ee8668442b830e84ef4f8f914d604005f30217407ce284cc04cd01e4478eaf9c27654f7ca080084cc026701010101c077e453f83c1908f4054c051fa1af11a2e0692069d81b79e3fceca87cb40a8603bf3e138543079c92ef079a9dc0a10010998099a026702fac0a820a7e078321e110a982d5746bba1af10d140d1706bd81bc40d5c0d8b036f013d9158e85560e36832a817be891f0a5d3d8d45378eca9f1ac10050be096a544fba136809b24a2e0ba23dd51ef33e1387dda2dd879348580072ba37edecfc22380f380f2f7a3305f0463d02dd879348580072ba1cb91bf60e07073383a1c1c6c05b144fba30dc31e433580aac0bc61618adc680c048f320b00f816331c9bac06dda1b791b7c868a068b834680d400dae036c834980d3c05bc79eb093742f8219a918f40b761e4d2395d1bf60e1e039b01ce41d0e3d9f44afa2de80bcc05c9461b01a1831e417407bd08dbb5e5301a2838da20250370837ac3dccf1ba0ba03d2178d90400420202039eedc395d1cb48dfb0380038780e10095f4bdc35a78cc7236f91a340d26034f021ddcb641001770284cc04cd01e181e360f1f03c90101017ce3a85442f866391b7686de46df21a281a2e0d1a06d7035280d9006d906af016f013dc8c471ed58f2681e2e8b9e05dd023d8171485c442bc216645acc859e033d025ad0a98f45a1cae8e5b46fd81c081d2c074905cf02ee811ec0b8a4901a0bb8bdc34ff849ba38781cce095f42f30232c2da417c10cd48c8f03240ccf870f0399c12be88cb02f305b282c00d9c5e4d41358206417447a483d261e950f61514ecee061bbcb434240b3d2c5eae0f4810ec20ef3078f03e980fc00fc707bf2223879323c9a07dd22e78177408f60cc726eb06dce0dbb436f236f90d140d17068d01a801b5c06e106f581b641a4c069e02de071dd1714bcf54603014e851d8867a7a2d0401449ba17c10cd48a8f02a501d680ee40f0f03e201f281f340f7644470146879323c9a07c72f50916ee105705952165115e60b06058391d987c5ab6094bbc86300319031781b7696ae43d121a2847988c7b069501b500dc20deb060f830983a12a2b75b3b01088230c1e701e5ef4820a783b811e4923359e5f41e181e36f4820f980fc67a413a8413dd0cd6795f3c66466d03358797c3cd91e82214e9e8b41e781e74f3821becdc6a173c0bba047b066391b7686de43450345c1b5c06d90378016f071ee85c446070c9e86dda16f10d1436ba331c8dbb436f236f90d140d17068d01a240d400dae036c834980d3c05bc107401001173c0bba047b0d9795ad285c444178211c43bc17c10cd48c57031603ce91f76888e05bb1a25865b87bbc4492223878350efe03cc81da81d4ce5ba70ce969a0b29069c121f040044cb81d401d9e0788078f81e48101c07844f77832dc4470224916a20f0680efc8a760cc7236ed1b7c868a068d034dc0d3c090f047b02e78493c10010ba0053c1e57a13301334040404070f2c1188e09ee5a82835792d522f7a78fc663a126cbca605ef22f7d6d108d0a04b5042d12d942b1e1b768dbe46dfa1a281a340d1b03708379c1bbc10b40663a1a0864342dd9c344395d0e5c8dfb0703837e81cfc0e36783505d0029e0809479103c6c46dda1a280dc20deb085a3c6e820021010101c3c7e05efa71b50d140691069d021dce38436ed1b7c868a068d034dc1a4c069e0487821dc24a4311c13dc8d5b46af21a281a340dbe6a2936f20ce11b041caf05d0029e0809417beb99345df17089de18eca877da3c6144cbbbec82f82f01978863c41475722238173c0bba047b066390a340cb706dda1b794470224903450345c2d4a89f746d7037ac0db209d702de019c10c008b8a44db8326c755c100577aa17c23dde3c3703c203b785a8808f6028d0dfb40f62b97576f705f0465b888e044923c1c444702e78177408f60cc7214682d4a8dbb436f227dd0d140d1704eb836b81bd606d90300216f00ce089b705c52326c76dc22387826efb2080285f0428d05a9513ee89d704eb1ea1820021330099c39fd028d023d8331c99a5036f23c191a2e053a035e0a3f9de30efe577f83bfe453b0eee91d9e3ba60f09079643b53ba683a803a9914ecee920800bbef1ddd21330099c0f06447b066390a983bcd147f0a76029d0f2b878f82e78177408f60cc72db9c1b7686de43450345c1b5c06e106f581b640b78067045c5232680cf43b340bf10e8e5b888749870f0391d7b8c2b7c0ae007bc444702c9d196e0e57502e8e5b88e406de86f5a37b90d140d1a06bb81ae900441e200f328a767775093742f8219a9191e0648032503b2c1df63b660f833b801dc13bad8338237ad1bdc868a068d037681b8c16c21abf0321d69f05c267744bba31dd20ee9477020796479d032dddd0cee043b54ee047534ee043cccee04795c24dd77220ccf5bd6aed4d0ca20e9743a622c1847ac0dfe03800257d0e740e6f048db2fb849ba19a91d1c8dfb070f03a5876fe895f45e7033c919e6067046f5a1a281b76663a1dfca0e9331d047a76f70937470f096a91236257e331c8dbb436f21a281a2e06b906f581af0146e26250ce13a97453582aec157e053c053b029bc0a743b4b5da43b5f8315079c8667a3a391bf60e1e07238257d0ab47f360800bb3744cd0266c17ce0beb1cfb0781831e05b482f8217f817fc0ec6766b05f04328b64f8200a17c1133c099f0785295144fb4ed25132eecde767a8b9f021d3b41849ba38781c8e095f42ad0a6a8cc7210017664880e72bd3b3943c33b378527294ec667cecad17d6198e45cf3b32877b3719832121840643c36ed1b7e868a068d81a240d321b0372d33b28464501919c7bceb2917ce3b1a46dda1b791b7e868a068b8346c1bd61c6d06f983778402419c2762c20251d228e5bc643424d909223afa1d88212d02e1c71b60bdcbafd0643237691bb686ee46efa1a281a2e0d1a068f01a240d400db606a5034980d340bca5061396d83010301851ae190a126cbae1463d8301875d8868a069701b981be4046a5cb6a12d00bdc9c8d759b0db606f5871b40ce085ee433f22f291be69c85068b834bdcb6cd8d075ac868a06db01b841bd61c6d02f722f2938fa1c8540b3093646970376808d4b96d4643a12d00c5c05ee4338216b060941bda757205f851e605c250dc286e2437222ef80d140d17068f036ec1b6e068e02f726c0c607a2f2a080084cc04cd0266c0ea00ecf03c403c6c1e3e079203bf21e111e0c8b9e02e8818a8196e1eef111c0b1a8334a851803c0a3bfd08a2050446b32359d0d140d1706b5837ac0dbc39960a2304005ccf2265c0998099a04cd813380ea00ecf03c303c7c0f220792040702f9c17d63a81421c813d91abc8d1a06df198e83bf2e7e0173c20251cf78e8e1748a8dbb436f236f91b7e86e05caf21a281a2e0d1a068d8347810be0d8606d701ba81bd61c6d06b3837cc1b9e069906c7816f00ce0b713054f03bfd158e85181d2d0321d0cf4b2260c3c0c7b0625219f9735e8c960326031d81e0c8559453f813600a5204fc4717a1c611bf60dfe071f839181474e2e6126c8bdf45ef2e65909681c6d437b21a281a2e0d2e06db811a10b582f2a126c8c8643212187874540bdf425a025a8177c05de0e36ad64d0d140d660a090dbb436f236f90dc0b95e43450345c1a340d1e042f81bc41bd60d67035e01a781b9e0de706c7819c16e260c4a454f019e81dfe8ac74290033190a300f0646572295c14fe04d802a8014a4124e84fc4479038bd0e308dfb06ff038fc1c8c0a3a6ce7054c054d83c191dfe85186fdb0cd605cf39f0831d014451ad6868a037303769cdb4e7b50874395e733109365ce70e76817be8bde425a034281a0e0bc60563a36291b1c868a068d834a81ad6069902888231c23441b791b7e86e0468b8346c1a3c0d4a06b381ba41bbc0d8f1b89b9b5849b22ae812ce096a025902f7d400e2d6946dda36f91b7e868a068d0346c1a540d3706bd8373c0d32090f42342296972c2065406250c868563a1a100c848c66422901778dd1431ec18ee867e450f82aa80c98046843c223c19089c0a7b026c0154009f8a29d4717abd9c27f4e670cc748300200436ed731a868a03449b0385cf810e9cbe42f7d17bc8bbe35d705d0085a0dbc9b44425a835e471b61a0e2f2a0800893646dda36f91b7e868a068d0346c0d12069e034c811a972da889e0258810311096124a126c8bdf4e38212d00d3c846a468d06988537814e83d8c2f180b580670467d0642830106428f77ad4482dc0469847b02e78495419f0da5c24d908d2846a5b5ea12d16b4425dc08b8366f124d0639031d08c785a7af42849b236ed1b7c8dbf4345034681a360d37034f01a6408d484b15abb0400449b2e42d0998099a04cd83c2c0808080e1c8ea36ed0dbc8dbe46dfa1a281a2e0d1a068d834dc0d400d7b036481bc41bd60df6034a0359c0d3c06cc034c811a508d4b92f424e023d96aec24d91296ad00025f025ec11760977032b0d0d915fe0abf02c522b9c08acb70d0505219c118f6342e126c8bde4cc706ed13770068a0697011a5097c094b4350acb111a2e0d070685034ac0d6c0511118f09365c702128419b620ba4e81a1b850dc486e443450345c1a3c0d2e06dd836dc0d1c0bde563582f296498e3da1774b2260b5883ae0dc28dc6437221a281a340d1e069d01a880d1cd97a417486e146e32dcb90d140d1a06dd81a881bdc0bdf449b26638d7ac24d93a06a0ba4370a1b891b8c86e44cc281a281a2e0d1a068f034b81b7606e806ed036dc0d44068e0235282f0719084be05cd8bde849b2252d0968045202f72dadc17948642466b0c668445877e8667a3a391bf60dfa5a8905dc6dcb0550026c0a4e824a271c012f4252e088ce2c60c6c2d9a5b081006126eb89343a881da01e1e0f1e03c803c9c1e0eb89f46fd8385c1d1c37ad474d2381c0e242c4e712d0937470f03a58589c12031bd021d291c0e070e024ca12690914597e0be0866a5c3fa2ffc191e06480675819d81d960efb03dca333d1d1c874a46fd8381c1bf40e1e03870b139bbc4e17070ecb8771c3aa19a919de07620763384d83b0b8538755b853849bae14d12b60ebb5c37237ec16eee19e1c1c0e8e1bd4a2b5815ae40420b7205800b2905f0473f03a58240637a143a4a1c081cb60b2a42ca22bc9069c10050be08adf02b801f101f4c07d403da2decc593cde5c7096866a4677033bc0ec4077a1acf07da82f8219a970840f6e07b307bbc132c37865978b791849ba19a9704485d802ec81f65132c05f05c17237ec1c2e0e571bae2415c0dfc8e0646ff0381c0e740741704b05f046fd01ce41cfc375c470da1c081cb61057030021968160c1726126e866a5bf7a255819d40f8b44cb017c170188dfb06fd01cd80e720e7b073f0dd7116f40e1b43810396c6fea10570c0105f0470b8395c1d1c04995bae21bf90e028e0646ff01c081c0e073a039f01ce00e820b7a1bfa8180115e406510593a1720667c17a40cb40b0602e4a16510b7217a26fa017c2479033ca080285f05bf18dea524068688074b282901bf60e2f6e83040142f823a396ec01d260be08ad702b50b1391c3c871046fd81c001c5e0e8e03a0013f113ee86685b2106699be2a2b5c589c8e1e438821c491bf60700070383a380e80ddae6f0a12031bb90ddf00be08e1707470dde10cd287104389219440ca00700070381d0188d437fd2a74ddca1cae8e5b46fd81c081d2c07490901b7a08447879c84478ea68447879e8334ad939bd0c12650934848a048bb2df834401940334cdd8c2f8419a90cd08669432c019406794385d6ed48dfb074b1203849ba12b012b4dc8a65e21eef1bc32385d0e1cab7946fd8381c1d2c074a0901819a10cb0065a3db732c908030e9643a623a691bf6070007038385c1bfe07126ef10dfb070f039f86e7e0401449ba12650934848102401b3e82f8237e91c0c8dfb070383a380e82368e0cd305f0470ba1c391bf60e07073f01d280cd08669432d328686fd81c081cfc071a6e832e270803040142f821d680ee407c403e503e681f168f2f45d381468132c0b7708408425808288dfa4703237ec1c0e0e2f072b81d0413ee90571b080594827e24a344fbc1c391c0eda420802893742f822b7c0ae00eba077501f390f328b27428d02ddc21108e57422d14b28370a37190d140d1a06dd81a89005cdc682fc43b2c1df60fb743cf2146905ac3bd81db6a3ec470ba1c391bf60e07073f369083081d3a9ac707da82002133013360404237306310cfd0a9b0228850486fd81c081bf4071a334b0631396337050321218c40c04067042fc22abce9d431ec0c20063a02fc219c1180c05dc02a7067e9b7a89368370a37190d140d1a06dd883ad1bdcd90612ee04bc181704698643a32190cf8062e033d02f7d0bf08dbe4613834681bce19861bb49bb71bbd364b05ef26ed10d140d9706ed01631162e8c864575818501a0e5c2617bea00706dda1b791b7c8c87464321a281a2e0d1a06d701b841bd606c8036c81b300b78040048610dab00bf08c6e0338218c00cf40b8745c5220dc2bc41001126c889e0258810311096249a126c8d07025f0bca83450365c1bb40b1742c6232190c280aeb6c290c0b06050b8783352391c1d2c15b114cf0401449ba1048104c04760477012b012b40ef6077d82e98132c092f470ba1c391bf60e07073f041bc6d1836901db7363609f905f055bca19400ca2c46a0a6cd9ca116c099667b70deb6a3735144345037681bcc0c87464321991198e8c0a0613b614834f365e868d01a78495434e90d3c868a068d036f8dda437ac3e3a8aaf0ce104d80a4d32dd1dbd2c7e0b950cd66a510418081905f0470ba1c310e1cab7946fd837f81c0e0e7e074b01c780e941203050ba19a10c1c8352126c9a853539093645efa2f790bb80bba0da5a1a281a5c0dda181e811a5190c84be6c9b0600432820a486838cb104a5c36ed1b7c8dbf4345034681a3606e1036603778868c18391ebc2f7d35d82f7a1bb48dde5003a1a281a3605dc05dd036fcdd7c37ec391426dc13ae1802080089364cc28d8982dec8deb46f721be10d140d1a068f034b80d180d4732f50400449b237691bbe868a068f01a240d40661a086c73da190e8c865005018c06c288c6e030a019c16666bd9a0bf097094370a341cfe1430ec3004a9e029341608119441ce150e05190223067e516ec25de1f770c5e031816f28200237690ddc868a068d01a240dc20d5e03660d47009f0b58502fc22728185c040c457510558643a3219401406300b85878297a1840c86fd837f81c3c0e0f6b512be3190f105e0933078c4b5735a6863d01878188c06200b6121b851b8c868a068d036280da00dbb035103678132c051902230d699169e0b7605970d6c915cc35c502392383d1bfc071e07430283d2e328aa718d50936449ba113808b205a142d02316c0c6005de0b84a252d12ec055804afa2b1d1c3c8a9606fd838ec284424dd16549088472ba396908b20dfb0380038780e10095f4465847192ef078c8200224d9416e2b3842352b10808a45ade0be08bfe077b01f241f4e0fbf6b1d094b467d825f8563c187030042adc679419c118cc8deb434506e882dc859282f8219a918ac0c5703160316817e60bf703391dd286ed21bb90d140d1a0344835780d98d5021ab60dda027c230a864345c113fa286a0461534fb866b019b06aba0c8746ed2376d0ddc868a068b834680d1206a006c3036b80dc20deb069b035280db20d5e0b82027c909f0b362455d34078317033e80cf805f84370a1b891b8c86e443450345c1a340d1e03520356c1b140d87035101a3813e484f84b820d018563cbdc06a7c8c665367031b80dd0b3330ce1241c5a9c84f882fc2ce100dc28c87434535008200213580c1016ee081906de57b70dbf85efa801c0dbc8c87468b81ba4633441bd0e80b2f1438001c41627424d90cf80cfb0643a3779404a8d1b06c7036fc66162b1e674224da146cbdf261401002126c86704da5a341c1a14096a09030c8686f5824d917be8bde5a82819c16a1271b60dd00dda06f30809c643c25f819ec33544b560664868383418190c96d8198f106f0b2906e818cd05ba045b0470829c829b83d8c1a281ab613e20b7271a60c0c062e04f92cd090d14356e0800867c1a75a13300f2209f243382cccc6adcd32009f08d5b46af2357d0d140d1a068d81a801bd60dbe037a019c10c880c8a064581918191c0eca077d03c980f9807d607e301f900be405f403310d32917740936484ca25f97b442a1c174ccfae08008936461502878694e09f246ada1ab90d140d17035001ab00d600d9b036a01ba81bd60d670374831dd0ce085f21a55842651556097e04bd813a90852d1ce126c85de025a0cc4c633424d90c0c170943220322819160646064703b281df40f2603e601f581f8c07e41a338d208691a1ca8420021a810d44868a068d01ba00d18d21208008aab027521ab11ab4868a068b81ba01a2c040c44d391cb8200224d9138e0429021301f010a7c346c44bf0d1c50d140d9b036a01ba818ee8b5b459b859686dd8379817bc866205cd33eb849b2afc51b0e8d1703509ca88200224d96874344904a5a177812cc345006332269c68b0884f15f8a12493f88361a0800840c4344a34590d140d17069d01a719eb41ba10dd2868a068b834dc1b0c0d3b68330400435021a850d44868a068b834681a74069c06c381a3057e2040c441b33d6868d0dc6849b225f809780b9e024a2b59c5ef410011bb48ddb4377237790d140d17068d0346c0d1206a00356036181b3606d40370837ac1a940d5e06f3836fc13e484f8484e0133067a833e3682b093644a5aafc412cccf5a126c848e19f4a2e6867fa3407449f819c14bce33dd67090dfb06ff03a581c9e481e3ba80400449b217b912fc094b55f881031106c041912d7064406450322c0c8c0c8e076503bdc1df40f2603e601f581f8c07e402f9017d019ae0662054382658088ccc02126c8bde45efa25f83ba88ef765e509364763812800ce0a5e702fc21818181ece8a16ee0446024d211c954e2386a09248a56121f0d0a034201560155e055602f722f791734cf2608e285944b3197b88200224d9678604ea440581018e54430b8088c0754676904014833811c51c1c870846fd81c001c3c0e1a024ca5070122c1052674688e6076701dc01dce077803bd01df00edc853e024602edc0b2c0b5a03bb232dc6614a552395024da0bb8a35e12fc2f2a080089364266069600bf085ee4370a1b891b8c86e442ef01a281a2e0d1a068f0356c0d800d8a06a781a880d1c04f84563a252d586a040c42130213c4bfc10011bb486ee4345034680dc20d5e02fc213304f9424d918bc0c8746ed2376d0ddc8dde43450345c1a340d1b06cd81b040da20d5e06c702cb813e48ac74304026ac0b428967153f09c704858a5e82fc218b809ac060804d58303c190e8dde468d83638158e8cfb054f023f902041b180ddc0ac7467d0c87999c0cd2d1e160f1a05f3b3358d2c042706672b34243450356c1bb409f243030c878370837ac0ce0a6ce5652a1b190c0c0d1a06af09f288e532fa83e101f4017cc0670597d21a286f5c69602138331c02fc23178190eaca506ed2376d0ddc868a068b834681b360deb036883578165c067044f922eec0c102cfe0dc28dc64345034681b140dda06f709b38397e321e13e4850446af227ed1a34050e03770c86830d060084bf0bde82f82385d65baa4fb46fd830580e6c0739073f0cbf03004c8e41f6cb2e15978906f858502de85cbc356c1b1406e806ed027c9158e8c8745038c6685dd10998200a24dd1cfc874043a0a37ec0e000e07070b81c401c0c049a424ca1228122e32c512bf32b5196887de8200a530849bc17c11c2e870e46fd8381c1cfc0e9603a50480c0cd095b6065b06008200a7bbc0b72058002ca2396d0e040e1b024d21265122e3285447f8414835021a850d140d1706dd836dc17942f7a126e8e0e4384237ec0e000e1e070d067084afcca35178ecac609180cb72acb0b0b19558cab51556bb66158e96cc65350aba194d21a281ab60b770cfca2b580a32051a0d0a83d3d1ebe8f3b43e02b20d09c20a0709ed0400449b235ec0d920d9b036a01658284a07c0452d2296d109e097740bd326219398c9fd16ee19f9456b068558b44194430041005126e848a048b8257d633a105208008ac746c52363d0d140d1e069b835ec0dc005ee42f1096c5921c2ae816ee19f9428d014641e768f4f454d82a5c213287b84350ac8fc1a2e07c0434e01af97be42ee8213286a04350a1a281a2e0d7706c501ba01bb4069c035f0c8ec1e9eb2480563a3d7d155407c053d2ac8fc11e4c58e0800846a4234a22e8cc4c100115740a9703dc2c8fc0f808a5b452d2213c243417c1196e13a358e924fb84ff031994834166462c48b4f17a1218c81e9e8bb76463051c14cf09365902a1270178e05ee46dda1b791b7c86e043450345c1a340d1e0344835380da806bc03608373c1bce0d8f190d218797b4cc86061acc122126c8c7b190682b1d1556097b03e022d790b342ffc447927a5820022ae8153ea42d17a3210311354047e0a45040058db0c1210c3c31d0454b0c7a51b7686de46df21a281a2e0d1a0344834dc0d400d7b036c8373c1bce2f4e084cabd190818854c021101ee15ef8a4660bdc8bdf42f102e6c4e30295d43e02c7580f70854c084ca1a810d42868a068b81b980d3806be17be0c4a82f82120454f8849a43288194161ec1001158e8d8a46c5a1b191b1e868a068b834681a3c0689069b81a801af60d4a06ab01af00db20d5e06e781b8021328bdf57a702e6c62ec10320aa80aba049ba19a90bd2051918b6a1878631a05ee42f10a575632e848a18ce8257d154c08ff024d2c08d0e18ab79467f837f81cf417821c3c871251eb237ec1c0e057a54ef0499470ba38691bf60700074b0b5690e5012030553856c8200236ed0dbc8dbe43450345c1a3406890350035281aac06bc036c835780d980dcf084cabec40818b17645cd82b9c0af8162a55a80c4a44b5a23c811f627a504d781f01138e13da62cc2f6902f7217884b6207c045550f5f8837a39f954fc468e0a421ee20fbcb119430f02edc628a3150587604265613e0f4f4319011501ebe8aaa03e025af80bdc85e24b63314c5876042651536c42e158e8d8a46c7a1a281a3c0db6037030e6849b2c4ec61ac0ac746c52363d0d140d1e06bd81b81897c2ae862360f3b449b2c27c1e9e863207afac4a91a2e06be036f017b90bc4097a052d896c43e0410011a2c06ce036882cb84cf605a2420621404140c04e2022f013d90a2091491ab7051a60f32c450c0130f245db8c425621a311043702c3f81a3c0d8f158f093642f7225f988642ae861a6309f1e9f04e2081930ac587f017b917948db646dd21a281a360d5b06ed01bb187ac36ed1b7c8dbf4345034681a3606ea06af0377809f08c86450f0c77879dac364176e30e507a7a146183cc1a810d42868a068b836ec1b6e0bca0bdd0632082ca37691bb6868a068b81a801b3606d1084ca2cb808a8168a613e0f4f5869a2ab87afc36ed0d141a260c64105946ed2376d0ddc8dde43450345c1a340d1b0344835ec1b3606d106af036381b7e0b2e0563a2a5c0f708bb70200224d90b4485ee533d8281812f4040c44f90296c08440f3b43e0214681116291848d1ac0c985083d3d20b28dda46ef21a281a3606a006c70426515362b1e13fcc262086890620a320b760cfca41bd189611a3446515ee849b2c1f4176e05ee46dda1b791b7c86e043450345c1a340d1e03500366c1aac06d106af0363c21328b2e0563a259c0a9805a0583b027c80a32c1ee0a323078079da222c16ec69fe6098c1d20b0410520800841c135f0400449b21aa81ab606c006c501b401bb409f2427c22b1d190cb05e084ca177812ce054c04d7a10700b408b2e582506ce820021a850d448d46468b834681a360dd603460367c18ee8b2e02710103108380419161aa17782d041a281b6c2f2a1a2e0db717950b4f17a1218c81e9e8ba6180c03ced0a30303416270c0d581d434b81bb4303608d33019468b81a84601abd520b58321a178ec0920e20870006ff81d004a7c2c0c412b040046dda36fd0d140d1b06a701a6412fe846844239b8e97b4a3e7849ba12691c2e870c46fd837f81c3c0e2604afa116425d4376d7a24c02d0d12868c4345034681b140dbb035102b1d132c23e8084ca17797d7c24d95fa4849c05e3826585fe68a3b05db817b90dbc86e0468b834780d820d8f58550bb702f72b2142e341ab91abc8d17068d01b040d8cb0aa0f70afee46af234681b7c8f9e0800afe40206226a813e48416029121af11a2e06de47cf0422045f010010802afd3027c2217c108e097f428c845880d50906f068d07bbc1afc2b43082904e21ebf2fd017ae109982ef0bf35132cbebe126c8ac746c5a1b191b1c8d8f468b834681a360d1e06a5035580d7806d1036c835781bbc06e0064322f7d0bdc85a917d981ee10a4284b13c0f0a3b17c5a23e815dc171a08008936454b0153012ce07b857c921a280d220d2e06ad81b401b760dda17b082f7d0bdc8c8645cd016a40b5805a042340bde41e7689f257a182c3c105e21da1a6e0d7b17c40bda42f74100109f0882e13dd04004206226bd7a1c1788174c2f79079dabdf00f80848c065b896a91bf60e1702230499852d2296d138e121a0a3004d80447818a809f8a95d51f2a194553e4b2304afc362d1b1c8d17068d81ba41bbc0c66190f2f521b7f0b9e17bd0dfb1c6f0d9706dd8162516762f7e109e1032080086aa0368036ec1bb4bd660d40868a06ed2f4482f723219135e85a9020e05a08563a36391a360dde5e890e464d47092f82002100815dc05c64479012184f4a0a5b0f810b0b15678c4a94828c868b54040096c1213101314098b026302638157c056002b10bc84190e8dda434501a805e648ec74e8f04005796a1020081207625da92f2943b303c2c1e345c120800af23477301f081014080f200b2ed843e4aed4849b2bc450a880546054703abc0eb20771078583c380f840f8607c781f241f2c0f975d3304005778a133013360e9e03b303c680f2204040b8221a811a8e868a068f0349c1acc06d006dd837681be406f8050501909115406390338279ac0cfc85a245a3216a416fc2f6a0800aee2475b03b980fa00faa04050203c200a868a0368037684dc28642431c9e6b976fa1d881d8ebb525db08ef7084ca1a810d140dda520d14250f812ed443bd03efd6eac1a283504bb3d0ec8077c07cb81f896eac24d95d16854402a302a381d5e075903b883c381f0c0f8f174c8321d1bb48ddb437721a281a2e0d1a037081a501ace06d106af02a1c1616044602e90bac51896597a5d3804004585859795d440c1f0797217e127e20bb702bb02d1911548419041589f2828d043d4236a11474b52a20a88de410050884043e3de1061e05438ba4d0dc2868a06ed27bc8b61082e81e5c888b028d0484013ee84e024fb093656fda2e680bd80bd71733a2eb81d7c0eef173f8190918ec3d6e1bb48ddb43450345c0d6006d4037081a501ace06d1133d81689167e900544552b9a413f60a0a4304017e118de0afa58a10c76045f8b5e8200224d95c460c8749e40920849820dda46eda1bb90d140d17068d037ac1bec06940368837cc1a4c260616eaa239808e808ea03a703b380ee00ee703bc0201c080c0a871719019c10c720d0b45cd821d8088c2e3803b4a14680c54121004fba13802488b0ae13e484f8430b017e109a8060859fb0cf3033f232585c5aac0b20df040155bc8326c1db484460f778126909328481048b84148200224d90c3c2dff16eaa239808e808ea03a703b380ee00ee703bc0b84519ac0a875c25068a1be504465b4d2c4d0b6101da5150e088b028d0484013ee84e0092201db90a588d7b435f21a281a2e0dda037b28938200224d9089408965bcf2df416fb0b7550eb00ebf5bdf077003bc2def849b22ea817560bae169b8bda8200224d95bae844a044b0b778190e8bb7130321b411b4ca7cd43450346c180c2cbc437d067e86ed2376d0d140d17165e21b441776981a5baa8a875b91093644a5a1a810d448d47527a21a281a340d1e06ed037c81b8c06f83e810400449b2239811ce0474047501d381d9c0ee7022302e9c176e2d99430f0b6a058622c4d05ed25b080bc40bc603b4a19c10a3406f652d8846d41a2e076e44fba1af809c014b219acb69a0db22e2a5b4814250edd2da10321231d876bc376951ae868a0603035ec0dc205f843088a5b8200a321d2d5c0ddb45ed2345c178c06bc12142a35d19e60c961605841bc3dde2b79024d212654c4a0917148a8eda8221010f820a41001126cac5956508b599081408160473811d0128c094716b5a2afc173c0bb705efa1b7951d8ac314b572345c180c0df30cfd0bb705cf0249d17be96a90d3d0400449b2b5051276049e049f017785aa6881757b909264495229bc487c19a91d2c227b4b550a6b02a083c1908f428fe5a7c25de56a7a1878b574977957ca28ec5618a5ab9180e0c06062302a79452c257d448833ca08028886043f0414969ea1f080fa02caa58d709365698a2ea8175c0f1a084e25ab90dbca8ec468b8301c0da22cfe080089365675213301334099b074f03c2c08080be705f5897791b7686de46df236fd0dc0ac3143450345c1a340d1b068f03358177606a006a7036b80d280d67036881b641be6069e06af0373c0d320dde06c787a2512969cb10643a2f1c59f8065c06252b3fc5734afbe14deb2ce0874058804550b46853b013d9087208aa05a32168916ac0b9e1677a2ae819ee097f448f2ba5849b219f9158e8b86025e09279671a1ea518ec064246ef2346c1b7eb1ae0800893656608af944bbc8dbb436f236f951d896ae5618a1a281a2e0d1a0603830180c3c0c46066b02eec0d1206a0034a01b440d3c28a54f44a252d168c8abf02a7088001154882b350b0400449b21124112c2cb758d706d406f5819c10c720bc616bd28ec5618a17c417767c5e0800893644cd013381e160f1a04a5a2aac090814b20dbcac31468b82eec0da29b864d9c96c225131a58084e25de82fb02fb819140c8b0323019b819bc0ec7077b817c80be82c67164722e7c176e2c6b457381b7959082e1e58fa85de59130cb702ad0246c53542e7811ec198e45c521b791a2e1b6618ec04e10555019095438296a41bc395e58d68dbb46df236fd0d140d1a068d81a240d40069e06e78377821328c874625229d8372c6a161c3c257e176e65720802888a02208414849b217400a780cc646f32379d0d140d1a0350036f817bc8bdf45e3817784a5c2edd614c1d880ef407c907d381f91620c3afc0ef007d14bbd06424e5c8b5a8d7a09378370a37190d140d1a06ed037b9449c23980ee8977a0cd4874a074d20cb8228046a9618a5de8ccf238192cc27bbe1c2e870e5052037ec1c0e0600474b01d290d24269c13542a7e0a6c0a97158f0dbb46dfa1a281a360deb06ef28938296076e854f8ac795ebab0910bec0bee0763ac15960ea9b850da28d1706ed8190918ec3d5a58368e9e57c10400449b2b0550892260655f4a7cd96010b03c190ea00a15fe230fc8e5437791a360dbf57d710530be1066a473f21d011bf60700074701d3024062bea19e5066e066f03bdc520c8b9b400f0dfa082906d006dd896e9161c2f7e126c8dda46ef21a281a3606a006df96c984e3813882acc2e6c15ce0bdf4f788b4685cd8bdf832c0cce9005215d01bb696bf168d2be2147625de94b885a2831105ab92ef41d981e160f1a03c8897791b7e8d1b06ef0930832141001572a88170266026681d3c0766078581e181e340f1b078f81e440f240404040702f9c17d625de46dda1b791b7c8dbf43450345c1a340d1b06d7037ac1a6c06d906f9834981abc0dcf06ef0321d0c84861e031c819c1150e2ba406252325c0b9c067e454f02a6811fc05bc17150ba715cba2afc14dc067e43c22325856f20996022313a3849b212704b8a22aa09ec88ce10ed27a4430f0a6c8150e2acb42fb0191019140c8b0647019b819bc0ec7076503bdc1df40f2603e601f581f8c07e402f9017d055d48ba715b9a7bbcccf42aac563c385d0e1c8dfb070383a580e9448460800893655a221b410da286d246d32369d0d140d17068d0346c1a3c0689035001ac01af606ae036f0376c1aae0d7a036d01a981ad405ee432121788178e295d463b0252d105409fb12d88ab340818aad403e02271c14b4852e455d0211c12d684f6447d89af948e2b37849ba25d8132c2b3a03e029e95274688ff0a590e1784e3aace84d323e68da184698200224d90bdc8bdf42f102f1c52ba882a12d881f01562829050321237691bb686ee43450345c1a3406890350035ec1aac06bc06af01031129689c7052d214b915740847027b226bd11f614860800aaf1084ca1a810d4286a243450345c1a340d7706ed07d7c0d7c068c0321296e90b44840c463b02b9816fe044e04e3829690a5c8996055d024182dac8521024ca13480f70870c4240909e854d811500b448b4642d482dfc2e46190a55a60c4a4373237391b9e8ba703450345c1a340689035001af00da206d906df01bb80bdc864245e3816a44cf605a2422727048d58236f91a340de702e70cc685558a5a854d811502834aacd187c0c4703108ab1451d86ac208008adb075b03b980f8407d01370a1b410da2868a068b81b781bb605ee45efa1909178c0cbe434704004200aa7c8213805ee45efa1788178c0bc705cd0a921188c06201537a2b681d6c075c077301dd00f1207c207c381f441f4e0fab04050203c4dc286d046d327bbc0d140d1b0ccf037ac200a86a6037d019c1153c067e464b017001936096b47b3a11501e8c855004cb0a9f0352c841446fd8245ca094120413740528424d26a387234395c1d1c0e9a0593a480c0b9019a20e001c224e201002080089364b6129f342abc06e14371237194c0c068a068b834681b140dda06f901bc81bdc26ce12dd232a84812867045bf0239808e808ea03a703b380ee00ee703bc01de80ef8067e4f7782ae8333c0a5b12d8876e951d8a8d54d9c8d8b46c72345c1a3606d106ef019094b748c6f0603a3cc85f302fa84dc28c4a4368a345c6e74a8c1546225de44478752844787698200224d9542088e60473811d011d408eb025103b9c0ef0077c12d881db954368c6f0308830980c84852e48a98dda91e62301c180c28b942e322ae80db0868a06bd81bc41954296e0800a5de474d83adc1d7e07640405898190da086d146d329f350d140d17068d817c4180e25b1069b835ec0de20deb06ed81be8195407564243019c14bc81e0640250dbb436f236f91b7e86e043450345c1a340d1b068f034dc0d400d4e035601ae41af606f106f581a500da20df3069301a641bbc0d8f130309b840c84a6ce1476231d80c720c6f06230301c167e8b46459582d580b520670500922ae8153c0a9a02a70a6f8080088aa5100211a5080c10f20800893642010201c09d2094b451b0a6d04bfc1cb91c0e38da19540a5a121d0400453582aec157e2953420102018100e080a04150a5c053248aef062303018514a8f2e42a201d640ee20f0e07c303e3c0f920f97044782e9c08029eef020a21468132c4426126ca8ec13e6842700bdc8bdf5204a99ed0bc40bc705cd015100a8c075903b883c381f0c0f8f03e483e5c3ebe9eef0345066781a6e0d7b0370812180bf0861106130297c4b621eea2d7e376e080086440645019181d940efa079301f300fac0fc603f202e9c15dc295d02f721b791a2e06d1036ca67d8200a17883dde1a964ccf010511bf60917070b8265824cca1ec52708ada03ae01dd00f120f8703e883e9c1f560be605f509b850da28d17036f037380bdc8bdf42f102e680cc00c4a4f77829b8333c25b11eef09365494212901d8e2606436821b451b4ca7cd43450345c1a360c0606f58376c0df4a25252088644076503be81e4c07cc03eb03f180fc805f202fa0a4511b7e8d1b06ef290683e0210053dde27a54240841482f722f7d0bc40b9a033007bbc333c25b103e0229b818948dcf468d01bb80c848c761ebf0400449b27bf051248b9a145c89f3451d8109c12ef2239811ce04740475023ac0e9c0ece03b803b9c0ef0077a03be07bbc333ca39a1b768dbf43450346c0dc20dde4f8f05ee42f102f1851a08ae605bf0960951ae0642463788f310a720a6e076d2a0183b7437691bb6868a068b837ac1be6067e0ce10b46459fa96e93b2c1f5f42d50376d0ddc868a0eb80345c1a340d7b0370819c10db20d7f0b61017e10b8c861106130326d3a741001126c8c46060383018514a88e704758251c0b8c86d8436ca1b690d140d17068d037ac0dbc0ddb036925be944f82cfd0da28d17036f042711f842cac3ebea409434501b791b7e8deb068b8346c1be60dde033f09074321424d917be8dbb436f236fd0d140d17068d81b841bd606d906f9837782d840642431c831bc47988c07060308048170e85d60ce10400449b215100a8c0a8e075781d641dbe0771078701f081f0c0f8f03e483e581f2e049e02508a0880818842205d38a1591b4ea7cd468f01804188c0c070302035a81e5c8a0a044781e850a3023e04f8b284b05a322cfd3ebe868a037085b0821680f2e444787bbd40ec301c50668b360f7e0a10d13d427f844478f2e940288f310bf089eb0370a1a281a4e0d2e06b3036ec1bb40a0a02f721909115485ac08d305a24fafa1a280dc216c202fc23cb9183e0c6f0447819091bb68d1706b3814180f4291dd4bdb0689434721a281a3c06d05025040053faa301c166c27cd1408010310d12868e4345034781bb406e440e104014211010514ff0280511e6214e414dc07b243dd212053d2c31bc15f4064246ed2376d0d140d17036a01a501ace05ae4505022e84554134813d425ed1e5d040053e289f34167e9f5f434501a241af606e1020625b080bf08f2e463781844184c064246eda37791bbe8d17068d834780d280d6706df81a680bdc85aa13eb213492f6c1001141427bb4455288e108d28cb704238297c3dd41b410da2868a068b81b841bb605f8463786428300831180c0823e5079729eed0da28d1706ed845203214100108028b3f4fafa1a280d1206a006b5810310844041453d4a1b791a2e0d670505040210a305c5e0bdc9d9602d5028983d4c12312c1c1001126c8c8746ed2376d0ddc8dde46efa1a281a2e0d1a068d834780d1206a0035601ac01ad60d7b06c301b501b5c06e106e581bc41bd60694069b035281aac0d67035e01b440db20dca0378037cc1a4c0d5e06bf836381b7e069a084e017b917be85e205e302f1c17342606135009b344dc22713453582aec157e274d42a302a381dbe0f96024f010310bf085bc02e7015d819540b46459fa16a84eae05c64304a147847f41001181e064e0505022a908d284240da18211c14be29ea4e8c0b4642bb02dfc0bf0896b077b90998200224d94e70273d4473823ac1dee05c652208670849b294e512968c8a032320cd8200210050aec0b7f02fc219101d940ef7077d03c980f9807d607e301f9008189723021103d3d0a32044604cb0468c20de1eef020a29c600f808536053701ee11e7689ba4bdb048c09d1a32dc1c2e8dfb4b5526ce136f2113938742118109416ba080089365382019c14bbc85f84473823ac0aec0c9a0b8d04004200a24d90c880c8a0323032381d940ef7077d03c980f9807d607e301f902132840c44b38115009620a870211014841e9e85c643dc21118132c051908b102b9820de1eef020a226e89944100115b60ade167f040042d122d1915bc05aa02d4815d816fe05f8477b8426512d68aba054d827e8144c3d7e4d8c24da08008936440382028105426c0136222a2815162b1e126c894b445382bb85a341001126c8a6b055f89adc129688a704b5a20dc5a3410010a88075903b883c381f0c0f8f07cb03e5c0bf08aef05a32106408a00609464b01118132c165e432d0312c352c9e9c199f0400449b217d017d40c1f02f8831bc4cf084020403894e50b780a8a054582a380cd80ac7533da16a00b540a261341830bd4d0a04e8453b814e533fc10010a709a020800865e0655a14d815dc0c9e05a3210602e341001167e841a0b450400449b299bc48508a8b054703b7c081891cc0f530400449b219b019e625394473823a811d60ece03b803b9c0ef0077a03be010181274262d4270030b84c8c8abf033f232fc16fc0c9b05a322cfd0b542651427809ae9325a271813cc09fb023482828455410f014f48469027305be0455417c10cd4a625076d215004c62263803b4a223c0c5420a40300226dc415427da4bce09f24563a21d919ee25ea52f485c684d7226bd4bce054e158f2619531189894135c89af427c221d9114c97aa19360a9a0a430abf033f232fc147c09ae45bf029b8167e8cab02d40c2f9303a2aec157e067e465f82df8168c8b3f42d4016a8185e8a270655a27ec14dc0a0a021e011a4455427b930141001126c8449044b05a28200224d90be088e6047381d381d9c0770077381de00ef4077c03b4a9794150c088f0315082901db4860044db81468132c12102d4b24da08d10b36046785ae8272027182acc2a6851fc19094b748c760368213a50d141ab20800a42a45cd094e50c3c240944cb813301334099b026701d401d9e078603c403c6c1e3e079202020203817ce0beb0ddc01738150e970a117611a62406a0bd1c2f1eef12af21890333c96e60bdc8bc60338218c03b2c190a176e05ee42f102f18178e25a7453701e1109180cb712d5237ec1c2e0e8e0f7c13a3839b01ce416f42e5a126ca5810338237ad0dec86f843450345c1a3c0691069701a901ab606d0034e01af80de40d47027b212181954094b443b214b808a407844234212300b5405a04f03a2b980a980f0652c121204284812624af01006126c863012b5895cd153c094b4350a345c0d6c93f208289a964583837ec1cae2c9e158e8d8b46c72345c1a3606d106f9837792a442ae84ac6868a0368037c83ebe067e45bf0b3f86b5837ac4a888c760f1f0512849b22edc173605ee462522f18178e06e646e72373d0d140d17068d01a801bd606d106f981bb812968670431802a780c84867e45bf1d96865ba238869b835ec1b0c06f1024305b002acc1005110e087f08290e8f46ff0e46820029208498224f41293892e1132e04cc04cd0266c099c0750076781e180f100f1b078f81e4927941001126c8abb055f894042c60247e485f229dc14dc0dda46eda1a281a2e0dcb0378837ac1a9406d106f9890b80ce0863005dd817b90cfc8bc706558252d485e040c528322729220c326816fc05f84ecb02be8617c10011334099b1262835ac22161e061c2e870e46fd8381c1d2c074a09018cce835029201267424d913dc077e5264218c017760c8742f7237691bb68bc703450345c0d400d4a035e037cc12968a9e033f245c41dfe8518054324d982d505a2849b280d50c5404b10447028fc412a0f064bdc01360216413f20d408d474345034781bb406f8483d242e0338237ad0d140dda0643231d83c0c356d1abc868a068d037ac0ddc0c864643a18e4e5fc1001126c9630123f242f91bb48ddb437721a281a2e0d1a0350035380da80df606a5035581be60d5e1245017e118de249204a5a17780bdc8bc61214218c0153c067e521781031139409ee501aa326c08a826be178e05ee45dd890a10ab0242d0685a18589a9c24d918bc248611f4094b82ef017b9178c2410485106e1521221a280c6047f2080089365217090a10c600bbb0643a17b91bb48ddb437723779178e068a068b834681a360d1f0350036180dc20dcb0378835280da20df30693035fc1b1c094b454f019f9485e040c52222910518de0afa1229a32e8185e89ce04e785599223a273c185e8a570ddc02e6c16fc2035459fa11480b54087b08550cab02aca2738617c2b1d197e2440064d05f8863782be816fc0b46459fa11480b5424320617a32ad14de052a021522e6c43dc273c37700c9b14f508a7406b0bc647cf0400445f080a05afc2f79178c7f0248480670485f24f246f5c1b851b8c868a068d037681bdc0c86431c86708200227c913dc8424021c040c8200227c909f089ca02720103113541ec6126c8bbb02f722f1c12968a9e391d1b9613e50936430f077dc47e096c2431001b851b8c868a068d01b401be40dee10b0a18e418f61fc0433822eec0bdc9f5f0ecb273650b4489673c5723c7431c831bc18f6772a08028937423b023b824c42f1c176e17ba152e282a0be08e2f511c237ec0cb47a760be08dfa4703249a51bf60e07071781d0413ee8c3a0c0105f0470f21c410e248dfb03800381c1d1c0740074d21a582fc231290dc2868a0dcd0bce12bf093645db817b917be85e205e302f1c1734225510b088804458a05f8460f830984674233c079d03a980ed4079903cf03bf80f28879c07978146446d6094b4258011180802893751b128e5908c80857042b03ca912be8a27519d8387d0aa8079646ff029f8196e072414d5093742f828dec0c00a38d46fd838780e2c0e4746e70e17072b83a38150e04014f77810510af40b2745952236809329b6842e401c490cd08e07074d1203849ba39fd0e808dfe0380038b80e48071004afa130809800f2a44ed88cec0f2c8a7e2e1906a04350a351d0d140d17068f037681b5406f83ba3234a0543810050be0a1be4f77838790e208712420a237ec0e000e070457838381c760e8e03a003a6808dc8600490182b3c13767bde0be08b070543886f91c3c87104389237ec0e000e07072b83a380e800e9a2855051a46550aaa144f0d6b435b235b91ade86b843450345c1a340d1b068f037680d4206f606cb01aa40dac8556150c088e0ee788c95430a1ec2126e866a5177217640ec20ef3078f03e9812ae07a6504a88268446ca310118521968160c05c94233239d90e001c1a0802885705838215813eea0df0b95040142f8247743ec884fc481d01c610e348e36420a237f80e040e070457815e80e3c0e1b03a481cb8164e8b2a446d012650b9006684667a15a01834285e080285f0433528b55133c04d003c023c3c448484fc432c038bd0e30871a46fd837f80e040e96038f01d2419e492030553819a519fc1422126e866a5159a2a3c0a94075a03b901f100f44a095104d088d9116e22c1460f817e10c040c06032124f2513d41005456e885705838215813ee8e2f46fd81cd80e7280c2080291dd114ea40e9089410050be0a24b514fa2b7c0ae00572040f82fe8164e8e574397237ec1c0e0716039c838d80b9289f7465b89de914da8614755413f134fc283e4532a1850ed92095104d08a5511b41c0038cc10050cd488b7112e289bd103404d9027e238bd0e348dfb038103a580e9212030334a325844f4868a06ed019090c0405f8460f87d91193e065819e509364350035380d9206d406f5874b11296867050910259d06dc24d9126ea2680321237690d1406a044c30936449ba18c00ce086f8468f0351c129684b004afa100508c87bc20802a2380934813f113ee84d9042b8414849b218c80c848dda434501a801bd6094b4f1f01150e9648584430a3cfa1cfca0a446fd81a201d1c19a21d348e070e25040142f822678133e0f0f078f01e401e4e04fa4543038bd40ba1c6a080089364fe0a2e68443c868a034481a801bd6067045dd817b93c7c0bc70e962252d12ce08a7106e810310bf08422060f87dd0fb2424d90dcc0dda0321218080c6005f843382307c0c2406f85088234780bc40bc706a388614129684b0049ba1ea80f5c095f4bdc07fc112341245039b02de8f5ac16a8f6cc1001126c86390637831ec43ba8dbb436f236fd0d140d17068d81a240d400d4e0370837ac0da20df3034c837780bf086704e7aa2eec08a01c890229080490818846944a5a73641574084712ff21cb02fc2301c180c21a34345034b80da00dda103822eec0bbc1e6b4338222ec08d09cb802281ce88370a1b891b8c868a068b834681a9e06ca06d501a881bdc20cc1033206b90cfa31d80c720c6f063d886d43d642b1d240605540ad921a64370a37190d140d1a0368036ec1be40dee033822eec0bdc9d9645efa78b0e6cc5b08795418012406822a1bd61d94033822eecee448551431e8dbb46dfa7a250d140d1b035801b841bbc09fa0b61019091e5486020557920e849b285842d840f2a50c2a1270178e04600e65882042f7424d93cd08bc60f35885cd0d1406a00358035ac1bd6094b44fd078f80ce08a9e028928374184c17e20da00dda1038218080c6005f84338230980dec8def468b8346c0d6c0daa03590844513f405aa0a2506e14371237190d140d17068d037681a9e06ca06d501a881bdc21220c850400449b224dd0f58879a43ec83e2c2d848c460bdc01b850dc48dc6437221a281a2e0d1a068f036ec0dd00dda106c083ad0d6c06ca06d501a880d620d9e0347019090bdc8b9a04fd0165818cc85e205e3880d119e6094b445f812c00818895f4415082d141a48dfb048d14128200218c00ce08bc60e8b217b93bf88612417d05f0470721c211bf60700073f03a580e9056e6115e10523db2809a126c85ee4f3422f7940fc8b3704bd82d693ca40daa5004867084c502af80ac01704435021a850d448d4743450345c1a340d1e06ed037c81bee0dc6037c05b080f349f4043180317818f6067042fc22f18e9d436ec41b02f7e37581b9634b1040142f82415c16548594430022bcc0b0810521c5e8dfb0e7306020603019090cfca0671bb706e806ed019090c0482e20cb41802160c18020802a0b44f7704148f530e5b85dd05ee825885c69062093686792480c195e19a2080285f042c201870935422ec390a252e11741c893bb30b5e45ad2213857f437ec74b4777ce81c3258334c1888187e17e20cf8319a2d84955436870b7733f304014335237e80e720e96020a233c9160e091a032c05cc8717a1c691bf60702074b01d2504ec19a91cfc874046fd81c001d1c074c0901833c90cb019a20e10a0894fbda1c0009d867ea0be08e1e4388280651bf60700071781d0009f889f7426d10db832d066882f8238390e108dfb0380039f80e3220290c010bbb0e9624f240c849e68430102cdc0bf09c814308836a91b568d17068d81bd80df81caf0ce11f5f032122cfd18de0c070bf105ee45dd819c10c72745a1a2e37ce1a5c06d006dd811a108a41ccb4637831ece6cc2bf85adc37ec0e040e9603a492638200224d9131c04694234220ac407a203f0e3ba321d190c8deb46f7231bc0d140d1a02fc2349c0db00daf06050302c08ac84b40258816f02e3437690d14729e126c90be4b57011481bb49ccb4345018e4e77417004b5c80bc20042f79178c0bc7404b0b7a0b950c760289216b9185c042915fd20221c2f04da09f9042812ff116d18cd1c81190d0dda5003a1a28e36c37ec723c42d00cc8856138ef094b45e38bde8bdc137785bb84728bdc10d28200a38790e208dfb0380038bc1bfe7a8a0c5c1f3a190f0dda5003a1a2817760deb0ce1170417bd0c5e3fe90d170ded0a37147f0dda46ef21a281a3606a006df85c105efc28ac1b769e89434502abc0d600d6b04fd0a26856b85ee10ccc9e9c1c3d0622190f0bc60685a30ac5afc1005126e85f0433527f31191e06480325033ac0cec05fc0f8787c10082889f746fd21bf91bfe8dfb06ff01c001d1c0e2e039201c400ccc97b802b3011b908b21fce12bf0ac60b8227f0c643427791236299e3f6a0ba63e730b6b05b70237d08e288b607c597b883450d3a89e486a089758bde8f4482f7917be8bc73cd70ac60b8221909190c86a24301034681b8c17e2080289374335217500bb005da033c03afc1e360f8f03e883f183f368e2f438c237ec1bfc0dfa071b81c78082888af026c811b9159e04fe141f040142f8213f113ee91dd426c8138013ae0c37061d81eb908288f7e451582aa80dfc8dfe039a02da81f7485b6063b07df1116c07d94fad819091bb4868a0358035acf8f42658237410051c1c870846fd81c001bf407193d45040142f822fc809b4103a027e210510e32871a4fa6a22bc0e000702060d01c200e927a4a0be091dd0300213f122e439fa1b760dda02f7216a43214316c18bc06300fa6813f113ee91dd42700275c0f5c8c1f07bf228ac15547c9a08028e2f438c21c651bf60dfe0380037e80e3c0708020a222bc09b27a7e0c8486390637819c13cd605f84603067e8200a17c10cd49f0f020a237e91bf60e2f074503a3809f889f748eea136009b40c3a0934a333d19ce194a0bf0970b0371237191a2e0d1a035b01ac413f414460d600d6b06f5827e80ce0863a0a230dbb436f21a281a2e06e10368817e118bc168a126e866a44578136409f887184f82237f8151e054a038f0a0f8200a38bd0e328dfb0380037e81c3c07083d4b10b44370a1a281b766ac215ae19a2142e8c1a0cd30736039c82de82e4c37f839d45afc36f410511bf48dff4703237ec0e000e07074701d300e827b8a216885d00370a4bac5efc17c10cd492694901819680cb0066943002327c679424d93d121e3e46f5a1bd91bdc8def437c21a281a2e0d1a068d834781a5c06a40368037681a5606b60346037180d640d47032125b08129686020319017e113f40c1f061307a2c3c088422045f9e9b82f8219a90e720e7e074b02e590c009203032c0136819e484fc464f81c690cd287020e9304144bdc022bc23745c5c20a4105109b81802142e8acf08dd0e7e0c010dfb1d1d1e83079527a40150c088b07ab81e080ed80eaa3d1f046e456b8669828c0f3e83d501eb80f60099624430400445d1e6f86dda36fd0d140d1b06f583778e60410013ba01e54445d022ec3cd08bc602d5079ac3c7c8deb46f721be10d140d1a068f034b80da0068c06a381031391205a04417846a849b22eec0bbc6e6a126c85ee42ef0252d0d4086a1435121a281a2e0d1a0373037681b540dc60321242d00c040b370625218485ad478a8176e78fa3c9a86120f23a2d6939b41a860bf08c4a4371232ec1a2e0df71a1706120308877f11a168dab468d86fc836a01b8439522d6a126c85ee45efa2f18178e05aa0338218c00c848dda46eda1a281a2e06a00368837cc12968b3f454f02df833f424d91bd686f646f7237bd0df0868a068b834681a360d1e035201b401bb40d2b035b036a80d180dc603590351c0c8486020319017e113f40c260309077f00bdc8bc702d50252d3c0888bf1ebd166b0b410abf055d0a5e82002103108c288a70288a16811574083712d7093642ef02cdc129684be16b50c3f0311017e10dc286e246e321a281a2e0d1a06dd837681b540dee0ef3a18e418f676e60c848630033822f180bdc8b3705ef216185ad4100111741c890206210d8235416585ad4100108d4896b42480105821e41770338419f033842ddce34c7424321431d87af4761918de0639063d876e43b5a0bb702f722f1c0b5205a2436821b451b4c868a068b8346c0d400deb06e701be8395c19c20c4405f84370a37190d140d1a0368037b80ce08bbb05efa2c38ecb424d93b3a86e146e321a281a3406d00373037c81bdc067045dd817b917be9cd944b39c8d82fc2301c180c1d94434501b40176e05ee42d48b3f849b21a801bd6067045dd817b9178e05a904a5a2cfd12ce0da6433f2346c37d424d93aa69ccb4e5f2259c08a804b405e3075c00ce086300321237691bb6868a068b81b841be6067e4603017e1187e75961bd686f646f721a281a2e0d1a06ed036a81b8c0642459d1c818318019091bb48ddb437721a281a2e0d1a0358035ac0dc20df306e7827e82168067e4603074b8625424d93a58868a06ed019090c0406320318074e40ce08bc602f721778166e0b5e46d5236ad1a2e0d1b035081b880df8094b42fc215600c22342e0dec8dee46f7a345c1a340d1b035b037180d6405f844fd030980a243d7a126c86a006a701b240da806e106f5874240c848ddb468b835280da21d16033822eec0bdc8bdf45a322f1c12968a9e2cd70400449b22f1817bc85ee45afa16180bbc061204a5a156012fe842815fd06020318017e10ce0861205e30b5f8200230fc0c4405f84370a1b910d140d1e069701a3808d084694415810c8206431bc0c720c7b02fc219c1180e0bbb168d06a006f58252d0ce08bc705dd85ee820021a441a5c06d00234a10f110941cd902f722eec0b38067045ada1bd91a2e36aa126c8bc702d48252d0d448d47468d034781b8c06f802fc219c1180e0bbb167f09364e5f22f18178e094b43502351d0d140d1e06ed01be00c8486300ce105ee459f016700c848b5e4e150dda86f5a37b90d140d1a069701a30360611a60a9c282a129685581a17093644a5a71b4153c1c8d17bf06120bf10bba12970400449b21a240d400d9b036a037ac081885960e3ba212816b68ddb42d722f18178e0d170637871b40ce0894b46f9817e1153c062e064d067e863d819f9197c0c0618950400449b222e8117666820c7205ac033822ef82f7416b90c848612030105f8869721a690d140d1e06f58377c190c8c874637818e4dabc24dd0992096e0935093645efa2598495424d90d400deb0c13894b822306e55089c0a8738bf0592459522bdc0c3c0c864b638dda8e27a5c110d4086a246a3a22d80d140d1a068f03d391bb40dc6037c05bd935a6061e33f31c2c46dda36fd0d140d1b0370837ac1bbc04580200a24dd3868041446fd237fd1bf60700070b81c40387284b604c7895f849ba2e9c0932849a44b713f484cb02e9c08b41bd50583816510c3c16f6376505d20e141bb2834506d489fa049984cb0116008b41bd50e0d237ec1c2e04994e0f01228b144100520d8885b028d1c0b8200a24dd1bf40e1e020a2257d08c80488024ca38690e0007080238a146837960f3a47af216510c3c70120e10849943800e1a8b89237691bb686ee46ef21a281a2e0d1a068d81a800d720d7b06b3835781b1c1bdc46fd8385c09348499448306fa1134c0a97029c827b90a08850c158f0a360df105a29155404e10537052c8211024581efe8aaa0270829b8ad7424d9126e8e1e04afa25d812968bba35430401449ba395d1cb68dfb0381037e81c3c0e1b089184148dd584018da1a1a250d18868e4345034681a3c0dda06f701b90b7b4100515e6083a0595212691cb687021c37068a37690b9e3743068a068d836fc173c198e376308b61e9d0bdf42ee06d2c5ef4395d216a1052173c6c021bf40b0708290dbb46dfa1a281a3606e106f583778d78c23d84b5c24d9331c0bdf45ef21770178e0bc604a5a19c11a8e8d1e0df1136608011aea0d67a2a1c36aa856a056b06e34b89c20ac20641005126c851907a723d7932cc1b47439821cc50e648dfb06ff01c001bf40e1e070781c301d1e0746046f222dc36c2171246ed21a280d400d9b036a0165836d0094b4daa0105111940fbb463b02f1c5af424dd09600bba04afa2f7d09800b9a09330937430f02e9c0cd28499424d219490980597e0c70063a02fc218b833846ca0d9ec24dd12ec095f447f8174824d4351d178c0d1e037c0670849b21a801bd6198712970b4b42d322bcc176c6ab2080084310435840c8398a37f83964448820a41005119c099602392383d2f328dfe0211020680e3c0731073d0169933180bb607a726ab132cc0dbe443d2346869341001126c85e905cf06c00360e8dbb434501a80361804724707a5e651bfc0422038f01cc41cf4040c42d32663010dc0bb602f0a3d391e7484b00d21894b8d0205ee10b4c8e1e46fd87308caf26bc10e6091362f7104004435010c0206424d90d12868c4345034681b7606a206f70663817be8bde4cc4094b84c7813244afc1a10563c42d0b7b465790e628dfe0707847282ee0341c338413102e0886a043512351d0d140d1a068f037681b8c06f80d69811c91c1e8dfe038f01cc41cf4198c07a725bd90c3c0a8733f30519028d03d3932be3cea08028936449ba17a433c60b4b42d322bcc176c1a8d0d58a29ac35588dbb434501a80129684b002f0a1cf11cf48dfb06ff037e81c3c0e0f020a2257d3408046411bd0a87355f05ce17bf1aa70cfca6aa017be8b9a0d4fa37ecd50c6960b89c2c7c353e8dfb0d50a69600c543cea0bdc85e2352d093742f48385cd4d4252d11ec24aa0e7805e14264812e024d410051bf40736039c8105116f40917058385ca86ff070c84bb069501e9c8a870d362146434f41a7f1e75040045cf024a9092888f70483840c831519f9838f237f838c4165134442d9a126e9a58429c83dbd0aa0050a471da1c791bf60dfe070f01c3012be84c9338b040145efa17b9173405e205e3868a51f768b1a02d8a1cd11cd48dfe038001bf81cdc0e76020a22de8122e172a1b76868a037085b08ccd46810349685690bdb83eed178e05ee4cb302a1879d4688434860f3a4cb302f7d17341a29430f1975828d05edc08e48fbb438422f1c0e0005ee438c836ed1b7e868a068d835ac0dc20deb06ef05bd90c3c19fe04fba3dfd09c00aab07af21180b70417b90bc40bc707dda16000b6285944b4d0e678cfb2187834081a10079d2659814dc0bdf47bfa2e6833f28ad609d1a32dc0e1c86684703874a828d011c91c1c870846fd81c001bf40e1e070d01c6413ee8ba727f705e9026505ee10bc28e1e46fd873c838425e650e0009d6038c89f785d38265821025c9a33d00f3a428d05edc1f768bc702f7236ed1b7e868a068d81b841bd60dde2ded196602f722f1c132c18051f770937439821cc51bf60dfe070f0383c0e1817b80239223790ad20519028d03d791e9c8f3a4ce0a25d8155c095f4ce4a1a280dc216c20ce2997486c506714158e8a973389053907b7a2e9c0900126a126c89374cdaa5b091b8c8d1a03510252d0960095f45d38130024cc24d9126e971246ed21a280d40197444a5a29b809600f7f44afa2e9c091212660928897a17bd0401427e227dd136c09d60829094b444f040c8200a111008801052177425ae1b7c8dbf468d0346c1abc0dde027c227c9190e8c864615018182fc42e7817742f7e0bd205a64b5305e1844f840c82ee0179033841a68cbd41001126c86e146e321b910d140d1a068f034b80d44068e0234a11a9113e04512d6f06310ce11716020021a240dc20deb0b7b21bb91a340d5e04f9213e1134e04d40206227282fc436ed1b7e868a068d81b841bd60dde0b6116f682d322ed8173c2f7e0802893745b5816d816dc0fbb43ed262482f70194307a7222d80a3217b7443f022182f3204144238237e911960dfb04afa38ecb53427f8088c04004bdba2b28159c0569028d03d791e74992542b0015882e0886a0435121a281a340d5b06b3037182d84188444d3827b913e489c60415817e118be283a080298a10bcc8601431ce186e44150269c08288dfa437f237ec1bfc0e17071501c880e600734026f0643011bc8b6742f3162884a5a23cc495424dd11ae08cb05a5a169912be8ae60258012e031fe09ee427084e8c7bfc24d91ab686ae46af21a281a2e0d1a0350035ac0dc20deb06e501b18129697f6455702718158e85f8454b8317c0c128f6f464b05288200a24d9126e8c7e063f85fad2d848fd643f5220a8134e06e14371237191ffe041443450345c1a340ffe06fd235981b1406b60351036780ffc0dfb059703fec1c5407e947fd013780ff80fce47fb83fd80ff40ff307f901fe01fde07f603fa01fc80fe00fde0c5382379116e08cb0be02257d09e804b007e52252d1fae8aae07ed02b1d144c85011f9709364227058a1141c8976054d894b849ba23280b040b664733a39ad1bf60702070701c5011bc845a04afa12200bcc261e08028e1e470fa1c411bf60dfe038001cc00e680dff0bc8810511194058216cd040044c50262c157c05620b82240690d4086a14351213880d140d17068d0356c0d6c0dc6027c227b9108c04d408698a278200224dd300a18260bcc860c1116e08d704658257d0960184f0206240690d128d16434622ab80d140d17068d036281bb406b606f702b1d0a9c0670431d019050a04289a126c84e20c1f827b92dbe0d5b434501a801ad60deb04a5a5f01155c063a0563a15383384100509a409a607b7a120030648dfb06fd0105115e60b4b4210a479c3994385c174e126a080288de422c058a1082886fe46ff01cd00bcc2d9e177c19c208008936449ba108811940582020622d990d12868c4733a1a281a340dfb06b3036281bb406a206f70383811bc844e022d0257d12ec094b454d82b1d155e06704318819050a1c141a0a720a6e07bfa2e9c2ff488ca02c10245816cc849948a80e678200a5a911c2e97960e1908d70be022d2d0c7c16f7031d02b980bf08670426a03268304c10010802861e063f031fc1fac87ea47ff83ff80ffc0ffb07fd01ff01fee0ff60bc785edd111c087e044303ce9082896c2437f237fd0dc48dc64372237f80e000d17068d034780e680710035b01a880d1c040c42c002d991ebc84e2049b224dd116e08cb0513a257d155c04b0129717ab126f09374bd4a23280b040b664733a1cd11bf60dfe07070387c206284c80265095f8200a24dd2f3210314264013282c50095f470f21c411bf607000398037fc16968af30829040147072383d1bf60dfe06fd01cc408288af3022c0b4b8200210050ad40569028d03d791e7496c24370a1b891b8c86e443450345c1a340d1e06ad836280d6c06a206cf01a382e080b2e020621fa5084404e203fd03fcc1fe407f807f785d90082888860579811601696873146ff01cb00ba22caa1bf486fe46ffa37ec1bfc0700070b81cc01c5c073403880276c1f9e8feb07f381fc80fe00fde0ba6a236c08d80b4b458d8b668ba305ce50a720a6e05d3812652d14126a08008936449ba2118144e8aaa055702e9c09328f7f44a5a12240960257e1f9484f647eba1fb11fb40fdb43f703f7d0fe28fe647f523fb80fd089ff028002b1d1f968a1b046b87e68200a419c212c1052126c8dda46eda1a281a2e06a006a505c101296845412d70a1645670509826c84fc834503d791bb45c4a0a343cea190e8c86462f818c4b85c1a281a5c11aa196e29aa0c70063a02fc219c11b8c8d1a1bdd050e13f7093644c50262c4a5c1a810d448d474345034681a3c0dda06e301be0b7b427ec8b8c18e07af4321d190c8c5f0318817e118dc19c20d140d5b13e5042920ab0d8a46c725b7d0d140d1b026a01b841bbc05f8431c0c86854b826982dbe2b1e18ec289e1b1486c64345034680dc20d5e0b6109ee8b5606ee85158f5e849b235981b140a0a4563a27ed155606b244a5a346c6a341a286c545b092392362a0bdc8bc71297068a06cd81b500b2c16ba08ac11a20c40527e13bc27da195414ba1a2e1b461b7686de43450345c1b3606d1059705a284a5a1170206432dc5cbc17882e5416001f7696ae02f721788b55c36ed25d036fe1a34379e196e2e5a1a3636fe1a3436fa13dc842413e50aa60a15051a09f90401424ca12692d14166c0b4c81051090214250f630b2a46fd8e5782f8237e91bfe8e0646fd81c001c0e0e8e03a601d040c0095b60901819a50ca21ec60802893747b7a530c7bfc1005126e85f043352323c0c90064a03dca1f052cf404994a61849a8200a385d0e18870e46fd837f81c0e0dfa072301d2808288cce4240815a0527c58a8b3542dfc4b5c100509349662020a212040f62941c4900906f87032381c0e8241be0900257e0802893644a502a2815160546054703abc0eb20edf03b883c2c1e1c07c207c301f241f2c0f97024f01284293c15cb430f057801e5c8a2e0b12858e114dc07ba4837a39f90e80874146fd81c001c0e0e17298116184483058a8266407ba43d4a1384296214b20d12868e4345034781bb406e4217d0e1746fd96268200a40ac49bc39f8837c10882c36161c42db01f19119405820af9257e43d4c4340b0bc29b80f7489160923106f8200217c12bea851903d4a1e852bf204994af92385d1c34858202c7037ec0e0007c6473f01c2018ec0600446f232190c02044e06ed2471c0a08868a04d381a2420642418122c07ba427095ae8af721638122e0499442f2385d1bf6382e080285f04836211c51bf60708473f01c000c008e1a072d0305c0932885b0b250937428d043d421ca10da473f21d0123468dfb03800385c20d8871008950126516ee10d0024403e2908dc95b812bf15814211057181e5c851a236d05f04517056c00f748916024ca385d0e1c8dfb0703839f81d2c074a0adb06008227011649c3419a92406066943342327c0cb233ca14dc15a622a904004296235ed0d7c868a068b8356c1a2c4fce0be08e17470da1c391bf6070207038382c1cfc0e96072d81d280c009057030083e2916dc159108680245c160e217a0800862002fc21b850dc892030345034780cd28d770347032580ca2040c43d9226a8290410050be0953608da8468c13ee0600479721804145c15430aa9010511054109645b582ddc16ec0f8a43e3250940f7495590aaf014b114b489060653012651c2e870e46fd8381c1d2c074a24c706be49e42345c0c4006e20bf1040042720271c0bf0840c437223478347437e91bfe8dfb03800385c1cae0e8e03a6012650be092694901819a5183605c8164f04014537014e40f7487b24a9c010511bfe94bd438001d30901c12042848126a080084014515014640a340ad603d4a1e851e5c94df44e30138809c207ba4a8a853e909e0151a020a220a80818868943450349c1acc0dda028224164455c17c11c0c94bd070381d043004100108028c460907213c80bf0868a037121b911acc0d17068f01411141486b60347011380c640c7b020623e29144c882a05bb822dc082890b611bd040142f8253ad1054041446fd238191bf60e07072b81d040c00905707c522db89f8c100108188689434721a281a3c069106ad81b9010ec05f8426a09f28200a17c129a08e17470da37ec0e040dfa073f0396c0828860042bd0415c28ae2caa0932849a4483053242962052c09d187ba8200a24dd14dc053903dd21ec90912048002409029838803818283810520cd48dfa46ffa49a51bf60700032c83a380e980cf2464f8669889b095f8200235ed0d7c8d7e43450345c1a340d5b037101a581adc110b02882144508c48846031c013e1188c17e2080289374270051bc28ec148d428d0276d0e2c8e2e46fd837f81c2e06fe070f8126527ec126a0be0931908d183cb90c008a2e0a22a29b80a7207ba43d9251ed1c2e870e46fd8381c1d2c074a289d0401424ca12690a62048124d5147408d1906f828d0276d1c5c8dfe073f906f8200a17c110b4042e024ca385d1c36870e46fd81c081c0e0e7e074b0396c0e9406004a27228a80a3207a943d0a41bc20ae059447c522dac16ec063203e32442d18ec0d6b49e48642898c83cb9145c1445429c81ec920de1203032886698200a17c1280c861e0310031180bf086e2468b81ad80d7c0ba70a088509910b4042e024ca385d1c36870e46fd81c081c0e0e7e074b0396c0e940600490182c9d183619a6282e93a3470ba1c391bf60e07074b01d2824060cb70cd10937424ca1269091208ff12bf07ba4277214b10e2c8906248b0e170933040142f8230e824d2140a020a2502484b442050f528b76088587c689b804fad1c1c870846fd81c001bf40e1e070d13fc88fd06ae82e901005126e8499424d22168082888ff0245095f827c24d084f7418c820b2917146ed213508e541b842fc41001080285f0486384d6c26ea1385027c227b9105c13c2460f82fc8187613cd023924a191bf48dfb03950395c164c841e057b240c4116c07c643d0a1350230c17e216ec07c643d4a4330885c1a286ed435ed0d7c868a068b837680dc442fa0800840149c3a2ddc16ec0f8a43e324d2d108c084a09d081e850ba413a5020a237e90dfc8dff46fd837f80e000e170747038b80e98049942772480c0a6219a2115e11f50f53048c02e90499882ca4ce1134c04d406ed2376d1bbc868a068b8346c0da80dae0370834d80db20d8e02fc223f8158e8c6f05afa16b917ae0bd6059b016f02e244cd494344ce03d0c356d1abc868a068d01b840ddc0c864643a453c0bf08c5e062f83e290f428b77045b047282f82186826c0136443060600820021318158e8d8a436321a281a34068906af013e110cc086e081905f049b0018010c144cda0e8291a34703816401c0c4a1a08028422042b811c516ee0b7607c521f19269609ee46ada35790d140d1a037081bb885f41001268210be4370a1b910d140d1e06ad81a3899d420b8206410011bb486ee4345034680d120d5e0206220b827c418c823f64166266286fe46ff038b84edc123024cc1005250c841445bb816401f14932346fd81c584edc1204093484214386237f83824385c1c760499424d245b0090207a143d9218c8134c45c613be127f0315044a825f69306098401ec9261e120f09f904d20982226dc1bf60e0e086384ae894c414d824881eea0be08bf224ef0dfa093ba100509b809b7020a21ec913ac05360f7505f0497204a8c25c492ea470721c211bf60700073f03a580e9006004901818380ba219a60d1436ee218e12ab2443068a068d81b841bbc42fa0c0212e1090804fc8200a17c109a412cc470721c211bf6070006fd039f81cb406004276030ec082884d9021001e85164c8c5f05b591718200a17c1218e12ba4276030e80f5291f5441d810511bf48dff46fd81c001d1c074c090181744334417c10c008741470383818250c8b7705bb03e290f8c8c5e0643a37690d140d6b222110d003d4a11c5229a0b7602fc21f1923ee1b8a08008c1f04eb817e10f5287ba43712345c1a5606b6035f125482f821360136e07a148b8a18c81f14918305bb8180123ae4a1a136e09b60300213b020a43639190e8d1b1bbd04014238a11c910ae04144457847fc3d0c1878225407a94931249dd24201244088704fc8200a17c124200ba709220492d09f887ba4276030e80a6c07b244db010511bf48dff46fd81c001d1c074c09018668892121808180c0604020024840248804fc43dd249410d140d2a06b5835ec2216051042962212c231435981aee0a0a0290044d03d0c10050be092214300221681cfc9150093309d604eb9221890721a281acc06e60916242d10dc48d17069581ad80d7c110b028821f19116e0b760238a3839204a8dfb0269039f88da43129183e06100308848850a2289d606b721ee91a340d7e14b5040142f824840174e04fc48d18180109b8060e020a237e91bfe8dfb038003a380e9812030cd30ba7236b05d2236b0d6b0370817e10c200c260a2308670437840c8901856c86ef22b1d1a36363a0cd48688240110260e810d0f19e5044e022c0475489043768643c45bc2834345c6b3c26d8136e47661a2e06b62221046e4239222dc0a208d6b435b21a281a2e0dda037103219190e90d7063b07c683800e0a849ba38391c1e8dfb06ff038780e3c095f45530a0f8200a17c109b204da020a218011c0c8e070e830f8a46eda18c81a2e0d670a0d06004707237ec73f41c20239427388a6c2edc633417e10d141b861a2e1af21acc8d6743450345c0dc20ddb02fc23219185445360d12868a0d2304d2026c81e850a088a0a431908ab84fba44e08cbc10010be08a2b0885814410a228462463d8212c141407a1426d013600c0087b244eb8461c3dd41005126e8e7e43a021d051bf607000703838381c2e07100703118b8200a24dd1c5e8719438d237ec0e00070206fd038780e100e1b020a212650934883a22ad05360a5906e2468b81ad8887c1001183e05f843d4a1b850dc4868a068b8349c1acc0d2b035b014110a20910b0455a1008231437ec717c2829190e8d67468b8ddb86050664849ba22bc11fe046e4284a130012be84fe4388a1c0871d41005126e8e7e43a021d051bf607000703838381c2e0710070310a5847f90a0830c0600848b849983450d7b824d239f91bf6385e0c701ea60bf086380643214451bb4868a1ad70c760f53040148998105121a0047145bb82dd81f1487c6485f237690d140d6b0888044d51c5e905146fd8e1e831509f7826c07b28833a2ddc16ec0f8a43e3242f91bb4868a06b5911b851587a9873f21d011bf60700070b81c400932848812bf0c6f0bf108af022c01e851f14851620b30dfa47032419d1bf60e0705bb038bc0e8207c6486d027dd09c0110b0f5307ba429b026dc3d9428ac18ec14460be089170583812651c2e870c470da37ec1bfc0702073f039580e340e5b086d013f121028b2745bb8307857b410051c1c87084812a37ec0e000dfa073f038680e3210da024ca126913ee883e042d04148200a2dac218e90670707237ec1cfc10da084b0420420a413b0300417c10c520c4e0c0105ba07c521ea518bc06380bf105ba206310c2190d08ca086421ea50f8c8d6b463b01a281bb4321a116e42ea16d605b605b701f1920623e2a0b188b174575818502fc43219190e8c6f062f05f8846501ea50f8c8c76144d0e0e46fd8dfa861f018842fc41005126e8e2f438ca1c691bf607000381037e81c3c0708070d841440932849a420a223fc115e095f4260046e86ff01c10210c24d917540bab0bdd09364337033784a5c10052116049a470d2386d0e00070203840396c08e4841e16550401441d020fc08e49071165509374239211c508b4046412bf0401483b012651c348e1b438001c080e100e5b0238a10b02ca4100510ac085b0238a16510e1087001cb505f046278312c300410051c1c0e170238a215824cc37e91bfe8dfb0380038381c2e0710024ca1269126e84724238a25b80980257e16dc0632190f0b7705790b2a85b78189058b418a00c4c180208028937438ca1c690e00070203840386c0932849a442b0122008dc896e12bf0401470b838bc093284fc44f9a189810b4041442f8237e91c0c8dfb0703838bc0e8204fc431406008200a24dd08e2847244650232c08b0045a020a2257d1bfe87000e2105f0470721c211bf60700073f01c6409f889f3430d018a430041001126c87c907d383efc806417c10cd48c56062d014207a741005126e88970226046e82062252d0d188d1a0d45093643d083d2c4a5c1001126c86890350010310fa0252e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21799 25894 == neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21799 25894 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 99, 106, 113, 123, 128, 145, 153, 174, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b49 b53 b56 b61 b64 b72 b76 b87 b96 b100 b106 b107 b124
