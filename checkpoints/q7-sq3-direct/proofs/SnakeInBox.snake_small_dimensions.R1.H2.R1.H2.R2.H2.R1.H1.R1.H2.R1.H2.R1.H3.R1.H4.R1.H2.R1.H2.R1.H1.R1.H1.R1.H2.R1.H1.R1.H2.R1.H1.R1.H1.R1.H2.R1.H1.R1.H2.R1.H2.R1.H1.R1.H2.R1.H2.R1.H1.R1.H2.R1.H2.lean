import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 103915460059277) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904807) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 34638307581975)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115943860034904130)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 131405666967755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (.fork (leaf 131405532684431) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858316945) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018385) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915945) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867061) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 2023543) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956300021) (leaf 141303956300009)) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980598971)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4276599) (.fork (leaf 4276601) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4440517) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1204339)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1335411) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 942147))))) (.fork (.fork (.fork (leaf 1597555) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691150412) (.fork (leaf 942171) (leaf 1794163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 37984780302) (leaf 38119047188))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 40133034092)) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915)))) (.fork (.fork (leaf 5046837) (leaf 5046879)) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5210739)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 42954826297)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 5407371) (.fork (leaf 5456529) (leaf 5472915))))) (.fork (.fork (.fork (leaf 5489301) (leaf 5538459)) (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 5620389)))) (.fork (.fork (leaf 5636775) (leaf 5653161)) (.fork (leaf 5702319) (.fork (leaf 46847615557) (leaf 5718705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46981849669) (leaf 5735091)) (.fork (leaf 5784249) (.fork (leaf 47518786119) (leaf 5800635)))) (.fork (.fork (leaf 47653020231) (leaf 47787254343)) (.fork (leaf 5866179) (.fork (leaf 48189956681) (leaf 5882565))))) (.fork (.fork (.fork (leaf 5898951) (leaf 5915337)) (.fork (leaf 48861127243) (.fork (leaf 48995361355) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (leaf 6046425)) (.fork (leaf 6062811) (.fork (leaf 49935000141) (leaf 6095583)))))) (.fork (.fork (.fork (.fork (leaf 6128355) (leaf 6144741)) (.fork (leaf 6177513) (.fork (leaf 6210285) (leaf 6226671)))) (.fork (.fork (leaf 6259443) (leaf 51680043603)) (.fork (leaf 51814277715) (.fork (leaf 6341373) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 53156618839) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (leaf 6587163)) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2b534255152e0e66074f01dc81dce07a907af01ec0a150851e051f028fc0ae450b4685a923e90b7c0b7e94a54bd3a12b056a684aa2a5c1ccc0e9e03b903b9c0f520f5e03d8142a10ae5305aa12a8a97073303a780ee40ee703d483d780f604cf0684aa2a5c1ccc0772077381ea81ebc07b025e9c97ba840a13281c9e0743077301dd41dec077c27e0936ed28b4867a467ba19880ccc06c106bb0dee40c4298061ddd04016836a1044104c087f039201ca01cce0e6e039e839fc9f82063d2837125ec95320726454b133b669cc16a439cd41a91d4e0f6e9b8905e14324b4015179e05e803110188c0c480c9e064f839f81d6c0eb707bf9403008d2056a681c2263c09900adf02b8851690ed0867a467ba19880ccc0ce60687034980cca0400454b03ddd0b52503b45bb02ddca072860613218eafc1e1e8f3f4e8d065ac4fb4b90c90743c3e16ec69d69ee807be42d409b750c0c268f68180de307bbc1528a044056a5955017002fbe376503c8a823c46c4201d027f25f949d663d3a0ad485e2453f015005efe8f4e479fa31dc5aec86f04379286d51b4e0dae03218317c1bfc0e1e038e01c0817ac84f15b3d056a428f028f8147e079843c8b0fe0787c15a99fc44fff42b913f059d4a1eea9fee8b4f02d4016a40b54075507bb13c2c3dcd28ac9d4a4fee03dd01ce00c7a0f5603aa12a6675bc10010bc2840e04cb0265c099804cd072701d080e88077103bcc9f3824a93f4d0e460744074f83a980eb24fc125ef125ec152c075567ea213da5fc53c4c747418f4152c046927dfa17100e78075803bd01eb80f6a4fc127e233f150b523dda92f733b61eec85a924bdcd3982b5215ca6d3c15a99f624f1d42d493ee10ae44e159b4f4fb6641d0769a41d01ca80f00078624bdcf1e82b52178509ec0a3f27b9a2638131e0adf02b8880b49f4485e9039a83d3c0f693716080085e167bd13e5d132c0997072701d080ee204f84ecd145a8200224f99f1c8440022101ce10b52441445bb4cd9a7c4a16a00b5207b966fa4df1849f2192592c68a9e03a703d598828cbf905bb0eafc0f34cf7b63b5213488b850e983d6439dc1d5e077903dd33dd0874c1ef216ad3c2e9c50056a671f93d810a7c0a7f27b3a1ec51e6e87a242d48e9be50553d949dd933b60e708730472f216a474df22ae0800893e67ada205c12ad33b69eb00f5603d8cced8200215a90bc285a903069282916ec0b772790215e815ee075107a7810180bc81e155d5f83cdd8e42366e0d4aa1b891b8c8dc746d381b541b5c06e6038601c700e420db606eb036fc9e440f664d7a93c949e4e078c482822a9c3cce86c24573211340cc8498e4673847e849fb3305a56c1a71199c06c420a10b2f1b9cc75fa676a1d39715d3c7096ec1e120800893e42d493c49102c081704ab0255c0e54ce1b8d814e15271f938dc9e18875124c30782a4d0cd3382b522cbc9d6c853c02b882b5c0adc4ef3473b83abc0ef207b407bf01ee90b5210a350a001ad58ae2866205bb019845ca837740f0d4ee5439901dc41e9e0f5f277613a947ab415a99c6e8f56453f816a49400ced20f35040042b5217859da2857a057b817a40e6a075107b7926180f048541053f83b1d1e6e87b142d49221116eceafe0800cec5440b039f89d964ea50e710495039c216a49ca4cce945bb45a2a761938fe75fc17850c92862303124e6182b5218f49d72849502a093a96492533b49c7338b29d4a1d969c34063d2734cead879fa1e6109ca0abe029aa4e95b29d39d89d4a07ba03b2a1ce01eac077603aa4ea482d4ca22849f215a9953285a903d89264909ec4ced42a401518735c879d43d223058286286b9435d235d91aee86bc63c511ea00cc406640333033380cd00cd70677019f81a1c0d26034d01b180d2c0cf703490333c297421710256a11e443ca855410ae08e81489c17850c928bcf0311818901cfc0eb603b423ddd6f08b78c430301529318417850c928495054b139710c460624073f0de111eee86060306898c0787c1001127cce51440b0205c12ac0957039c216a499da46c29bd94e28049f3390109ec4e3f272221d381e9e04a304a703d59405a05a95c574ced43d8a16a49c29282a9c7cc7b997d94e372716338ad9c728751930d492442d4c6c2849f219250a98054d02a702a780e9c0f4f04a7019387b0e1e0297d4078443c101d1a699c24f90c9285c502e301de40f6807ba42d482ef940bc149122e4a1e1916ed2faa0ad4898e04c78132015bf384e90741e1a16ecdaea0bc2864966f8a2dd89be88bcf02f4018880c480e7e075b0422d0cf48cf74331019981a4c06650b9d03ddd0b522e430787a93e42eba2e3f2345027f95c8204d102940f3f82e1128ad0b527d8e9bd24ded2515a16a43b2c2a59f9ac1ca949f2175d9b8d05e14324a2f3c0bd006220312039f81d6c05e6032681da12116867a467b233dd0cc406640333034981afe0665054b03ddd0b524dcc50168746835b03abf1e7f0f0f527c8cc182eba049e50071a508f0a8725a4c1c97b82b521cd80ee807a803db01ee09b7884c87af94da7993f040142f121328099c099e072781ca40e8a0ee603ba83bdc921e84f60777216a48d80ca2245bb0152883a013f20802856a42f121478147c0a3f0290015b015bc4d98426702678133e072903a2c9008200b362108280471039181d101d3e0ea6074721d550b524a226486a12540a920b7696c1093e4324b35d90a9c0a9e03990399c0e9c077107a781ea00f5c094e032701e011eac85a91ec3ca22a6ba31ee6518535c10e6a078264c1ca438200a24fd9ac68826043f825980e48073942d492889921a849505bb45d6a6aea1cd80e78072a4396b0fe072bc18f49aaa854a054b12d990e8c4a5b42d48784a6a821e0d0f6485a920d349e7a6a4a1d601e1ccbdd65bb22dd80b5324369a88874643aa307280b53279e9a7a078442d492ddd95320b7625b24b69a5eeb21d516ec05a996ef4c9f2678134cc0e720f76031ec924849fa16a4934a4b7764f922dd896c24d2a65e90f0e849f215a908d24d082682b2f483c2a9a955d5f8d9b80c0c06e2477f2435028ac148209a20369c154e06e6037601be81bfc0ae64291815784e7a0eff633b02af8095a877e532b8dc243c2c15a915ae4cff25e907855665686060a4104351e07c24fd97a41e155d5f86a55933c891e030303bf90dc484ae09a20d94c1b4e475e1dff0f57660b216a64d2c15a909ec0a3f02e04ce5a50501ce40e70075492230400449f332e910fe04400221039980e6c073c039c216a494449a756390824fd757e1a955b37039790dc48dc646e3b1eb01b4e06d506d70395d0dcc070c038e01c841b6c0dd606df8d2b5702e3c1844530120c08da85a102328d6b825a41001127ccc9f264ea11c811cc08e7039203a780eb00404040781284094a07545016816a493444a22423486a551b8e8dae06df843540eac9491765707b242d4c92282b5330716f0c0541039c83dd81eae063d254ca11a4169e05a803dcb31c80f1ca4f926380ddfd98fa079d42f124355749e06de5ec921e911b4e4c68431c82b3818bc1acf2fa9064a43180156421aa86e056002f6491b5e0641032f01c0c2bc4140c98de86066eff4c3f03cea18c06efecc6703d22435518eeb0020802893f42f1218700a6247860ad981e555c7e368d436f236f91b7eac0046d381b541b5c0600037301bb01bce06fa038e036d80dfa070a038a018410a02052402fa02f9c4700a34a24c782ad8082c9112425a2217e39541494981437cf4ad981e550abc377f42f1219290c38368d5d2781b791b7c8dbf43d22369c0daa0dae0810a379c0df0071c070701c50161c08a7028091d540a388610461b017c80ca485d039bf4c16260a21cf81eec85a90306b6b887aba16a659ec11a497e0073903b2b303574aa86063c2b07b94d3aa1819d37415a9154e37cf63bc11e1d0d8286c24361a19880cc806660330834580d20068e069381a223bd416a64d1415a908e2072303a203a981d1c8755451f816a45ca0ca0a42c8b7bd872701dc6434c24fd09ec4bdd4238812c00e460744074f81d640c7a4bde254ccb6082d48755a5e922a5c1ccc0e9e03b901ea41ebc063d25e992a6659ec16a47abc18f49798975d65e6a16a65bb52cfa5bb411a496ec85a9251121254978a85c434eb093e4324b2ee50a98054d02a702a780e64074e03b883d3c0f5d1ce694604bb4439a81ed492fd28be127e856a4325320e9171e05c8039e01d603fb6b66e143481e990a7a4ba4428f028fa5b7c10050ad4b6b84c03218280d7286ba46bb219880cc80666034681a681a3e0d17036692e196cb48aa7055f03cbd0a004675028321279093a84d1024181240298c40ce0ad4864965b7a1e4113fe0abe1b53a2b991b4c855506d38194128c406f0172930caa486c6c082b523dd80eec073803dd03d580f632926967eca22659f099110f20c1aa1e5f0e560787078543af41528152c1d7a127ecb6025aea259a2eb424fd096249a41d1d040165a08ea2d0efc8f0e03af26a558e4206e246e32371d1b4e06d506d701b700dcc071c06eb036fc0e0412ed23d00105909200462239385a342ca4d6362ebacb3e07bb48759b374a22849fa15a90c948967054f815400aa20552039a01d400f540651076322a5894788b7625842181896508a3f258487818200b2c340f5acb114baea3d5d1c3c8e1f43892369c0daa06d9036d01be40db04aa05e4f83c5d8e48471b020b23c99119e94fa0f02ad6847aba10f255052c240f02c990248e364a9b37175da55622cbc9570491647aba15a9923807815b3707f5c1e6ccadc455392b99300c860a058f01ae51aec8662033301a340d3406a803608345c1a9c0c3f42cb0dc710b32c67502e6851887934100121a8351a49a20ee3c103cc676021201e85092242060ad485e2430e03c5d611436a746d321b511b4e06d5037101bc00e0007160bb1a37fc0e1a049e4b9e0587409fc85784320016c84e7a0f26430a02f5909ca060505b721e85157c050d42ea02238aa4c15a90a3c0a3e051f83c991e2e87814b9e21bc11b4e0da6070f36a782b521eb51eaecaa3428f028f8147e0f26579d0f17a48b32a7808d2366e1b9cb6dd830691c440f02b66e1b9cc92d82b52125494b684f6051f81504952087a91bc30f57849f328880f624793596cacb5969f6943145bb016f00ccc0662030301af119ee0d3706a701aa81adc06cd0673033b85eee06680256a333c29740469253383bb892440f76039c81d540f72ca6b1bc710d582a4015180f3ab2e20f49093e42b52d94815ccb2cd05df2175409802286424b215548cf423fa948c4a5242bc839b81d4c077503d481ed4947a1e0a1eae078442a503bb80ad4873903aa83dd80f644924428f028fa51dd28890b7c07a994790579073703a980eea07a903da9260a517d243648b410050bc487b2251a21338133c099f865d0755039c83dd80a9521d61c9d21a61cdc0751075301ed6455415a909900572039281d900eb80762076701d764bdd279893e44a13250b9279c0ebc878203b481d180e54078091d904ca072783b980eeb271e0ad48a3f2505213281c9e0743077301dd48f261d76080085e16500215e40af40af7073703a981e9e07b59109040042f0b22ad132c09970266013341c9c072803a101d100ee2077403bd499582b5216f80e4a074003ae03b1c0eba49e703af228fc0c1adef609ed278a0ef207b4102f1268c767526fc93b28732073383a7c0f5007ae2334a1528966c10010ad4c9ca440b0205c10fe0723039b01cf08d80854a028f028f80e5ac25b1caf486924e3a15e64d5415a98b92c6c04607818280ae0490d4fd1874082b5216f40b7c0725039301d900eb80ec703b101d041d9e054a238fa1478147c0ebf475f261245c72486a0b2941e5873701d441d4c07b5244149869bc346f2998316e682df45c985bbc8ab83a3215240c7b1c7e127e856a477f214f41dfe84911354812d10902b1c2080a040805e7485283c22152a492413da3cb4121935041b050d848662033201a401b2e0d2706c7219ea4c11260c92f722aa0b521ec616ec497e0763a16f83d8c15240f62a6436ec9040042b521785131c098f02640132415be057124b1a15e815ee0e6e03a883a980f5207b5020301024200a8662036081ec591061886927ac95f24af23a7a4aec1d624aed25708f18516a0800893e4238811c811ce072403a0218f4152c07545016922ad16ee0b761d5f83a59352a86e246d381c703a32064a469383638149e8529426a818940c5296f6465316a3a499a11c40e480e9e03ac01d190e8085492378b1c803aa4516919ee866606bb124b16e74515a66e03c5e9254c9231eed492303b2a18f4152c0755039c91c7c3c246018a2b415a90af2075203d51246d099117a60c1accca923284958bd307645a7dacab03d95244c0f02c8ab1eaf04f623600f5783aa81eca45741da93cc8e0960802856a42f121478147c0a3f247d21338133c099f039481d141dce0ef703b6a1da91daebd6502a504fca474923d90ec8c8ec0f6548ee247923b1991d83d5e918ec8eb647601d5645741c990e72b2ac8b9307410767c88e824a922e18b928c0f030301874152c15d1245e923790f5517a60802893f432532321153e055203a80257c0f028f174793259ed0f5a96890b2887e112bfe0462037825a991b4e09b62e9b48c5074703c3a450c1005127ec29b423a011d4096205c21320849a8200a20981cac872e4b49072c839c922c4916648ae47b748ad849fa12c6456c1d400f540f5707bb48aaa2f481d56455418362e4c10010ad485e16447122850af40af703c1228fe442d226d8b9286061956018344c2e1d7a0ad4c898451f878483c231e4c0eca8a962448a18183eb269d6517e94cf0facc678827b122080c7a054a0200217858e3e857a057b81ec539e086066ee5056a428f028f80ae0054a2436121d588288c0f030301874655815d190e7078e612d8795a14d83af91d7e8766571c8594490d4594a0f18c25b1e4f42cc127f040042b521785081c04ca04cb0265c099804cd039401d080e88077203ba01de8080a040805e712149147e0769641f22dda4225210116ec484403b4b212c0eb885be0eed0a9603bb215a90c1a3abf03b7229fe3ca415280eec85be1322075ca3de01da50a944839241a01d710b851c7a0ad4851e051f01db184b63b5a0ad4c82e42a0029f80edcc55a1dbf47de02e005e3c902048271750120743b7418186516c7520324a2efd0bc08cb60e97916c18e6b1cda0ad4b2aa11b105e5c2fbe0ed6476fa5f948ea8876c433102af80d34d94e127c856a4324a1280096a47fc03b7211e40aa80a4f46932349d0cc40664069b01ad815cc8bbf42f021970a6b424fd5d4086300baeaedcc1c3c87104388a5d711b4e0dae06d781980156c06dd036f01bf00e000dcf06fb815e109688524026282979404808df4236a243816ac11663d441ecc2337018850c0c47cc435aa1ad90cc406640336834780d2a06a506cb819b00d1c06a9624b056a4a6725f540cc40eef43468435516ac468a171f893e45c722e41076b21db9154e7ea20ad48a3f23dc216a43bb415a98f5a075c63d7a14f00a7c0a7f076faea183b751e510c1a1dda6f0c1dda0ad48aa7026911e48282c1ae51aec8662033301a340d340d170366ba14849fa1929114c046d4232074d409688652455b81214f32d1d818ed250c63b2013e26f2ad3ee0d1a868e4331019900d7206c228cf0cf75972145682de01af16f211a0e750a30fa127c856a5bc122af809cc0aae02ab0e9f474e884ad433101225c05415a9154edf860d728d7646bba1af10cc406660667019a01a1c068d06930345c0d240ccf6fc31e5c1e2d06b946bb21af10cc4066603340337819ee0ccf3cc714cf5ad11e5c0f19093f437304c98127e86e60376012d1175e0465098d1e140bc5067a034a97f9835aa1ad91adc8d6f435c219880cc806660667019a00cda067a068f01a540d4a0d7e03640365c0cd8068e069381aa40cf00d960362473784a701939ec3c1a7589dc5774324c15a90c928c2f18af819410bc08bbf4366253cd0cc805617a93064a43292dff0cc1c17890c040601086309b6045782c38a064a7d46d3416a6327411a638846a342eba15196e9b1481086a01001127cc61a571da22dc08b8081e4447a6ac82c8a05a82b531bc5099005c02384a16a00b52bd068de407541a7da18182f1e378e1bd291c0065541e3a8dfc10d50f73056a575005f7c6eca2f7703cea5f94154e079558b52c5c50b9ac59e0b7d1b028d5a8b2f02d411b08660c46cf636022ddc8daa86060c0321828163c06b946bb219880ccc06a8036083538187e859602cca173428c43760075fa5e3cbf545158290410d40d4a81d004062ef160eca875408e001279093ac6c81d4646788200a181809fc89fe442f81084a8d42dd83eb2c5c943030303c0c141806435ca1ae91aec86620332019980d1a069a035881ad40d820d67067b81b36321d1a888d4ac6a642d49172516ec2643813524fa0f73468c42d491a362e4c18188d1885a9060781828300c86b9435d235d90cc40664033301a340d3406b1035a81b041ace0cf703669190d16ed17520ecabf350f7306f043792369c1b5c0da60373036fdb9ac1ae51aec86bc4331019980cd00cee067b8333cf59c17340b2c5c560ecab6466c5b38500ad506e243722369c1b5e0da6070f03798bf2c1a690d3a8662033401ae0a6742a5c1cce074e03b883b981e9e0f5f1713815288cb2860607ab3172516ec05be084f876287ab319550b7c37600ec545c9460781828300c86bc43340333e326416f4182f17260ad4b7a04264897f8427e076242e105464351add36127c856a6316a2638131e04c82317118d0095a8471039201d0c1d3c07581bb00740843f81c8c1c9e0e66039e0dd80392d18a049f41781177e85ca02ea07e3631341cd80ea412b60800893e62e99187108800442025102e7d7df80a0f8ba3461950cc168592ff08d78324a2e7d192c093e449fa15a90c9485d64252813086558313f429e017008bf0855002a881cd00ea00ee703d501e050f5a8ec645ab07f5c1e6c853d03d0a12444e7a908155b58dfe8200a24fd8bd245f24413812c62ec410050bc4c5e8426701ca41dee076a43aeade983bc43a9e27fc24fd0c94c5da42e4017240e7c075a03dea3c391d9e8b561b2d0da9908ac1e428bac45d44fd9a7b44b734395967361c9a3c2b026a0b9a1e8a187f087f03918393c1ccc0736039e01ca96556395e0800893e42b5310510a78057002b882b5c0adc4571443f811000882044202218255812ae07230727839980e6c073c040701288094d16b20c928b9f432826bd8358c17858b2a8bc62004116742904064942f022efd8b0a18860ad48541053f81c95757e397a0c9285830a4102efd7eba06204f52a32d8fb8516000e74948202b521781177ec58745cb8fd5c0e5abf500395215047e6a1c960c4286494361219900d640b9f464b21aa82b522cbc2904421409d382efd1cae85c01fab81cb576d2072a42a0814f87b661c960800893e42b5314ed08e204720473012a40954072403a183a780ea4075822a881d010a820a7e02a001d190e988e9662ac4552831801701db9c95dc756e14820497221dc0b80ed327e8c1d5a0ad4c54b429f029fc0e98ba861d2d074642b52dd810b86175d4bc7838790e208da706d701b881b9e181e12ff83a590a7a1d320bc2c4a02290a17100e7a0759077b03d780f6c10a3571921ad51adc8d6f433101998199c0661035101b105ca8062043c322fdc681c43371d9d093e4324b138d8a0c8a9702a702a781cce0e9f077301ea00f5c094e0327114458a10b9520ad487806285a29f80f40ae26752d07625ec3a97f90cc2a5700cc744e1486a052084bfc05e045dfb13f8310d06983b2424f90bc286c1436121b0d3d4406620332019980cda0d16068f01ae45f62068e069f01a880bd4a614204c2164917fc3d5845fb814010a2a84c16c8f44d9226f052080bc0c482177f093e4324a25380c9c44d10c43093e4324b12e10946094e032601938899686c1436221988199c0d6606b7937b82f0a188120a044bf05dfa1ad51adc8662033301ae40d441ece0bd5184c433101a840d6206b502f029ff05cfc4350290405e045dfa1885080085e14360a1b090d869ea20331019900ccc06b917d881a381a7c06a202f5302610b2a883e020e0508849f217850c928bc6224085208214605e045dfb121d87a68621454f01b050d8486c34f4b019880cc8066617d8819b00d1c06a2221e8595849f219258904894e03273e788869c41c849fa192588c48967054b81cd00ea00ee703d503d7869f60ec662378fcdd0c4294820ae8a5790af5c5208268810d40310a1781177ea5fe0360a19883edc2fb11b370dc243d6c24f90c92c4344310a1b050d8486c34362219880cc806660667019841a7e066c034701a881ade2e5412ff09564214605e045dfb10e48884854e054f0399c1d3e0ee603d74417849f217855f62261602c9217c00b080508425c889e8200a17890af80ea703d43f4d8200a17898858857c075381ea00f6c34fb7e9b15b24360a1b110cc40cce0330835bc5ca810a302f022efd88388e67074f83b980f5d106e5f62fcde127c864942a702a78129c064e16b80780849f215a90c92863d21fba17100b8a05c6073b81cf41d5e0759077b03d780f6c04a404a7817790d6a8662033d052090a3c0a3e051f83cb92010878642a5425b849f215a90c92c37d454b815300a9a054e054f01cc81cce074e074f83b980f5007ae0251825380c9c43a54281828f88736076261e681e0187aa0ae6434d21a750cc40668035c061305dfc15a90992f61e0bc2862148b821b0d0be00666437f05e161c490e980f58c3c11d48a178586fe062045fb817f0870c16520bc28876021b0746928a6866344f70269c0cc8123c09d8017a90d2c0792431022fd80a6a0466030a81e810aca10d5436f2369c1bce06f80280851c8f3d9050878b30e3887360762454b0cfd40f009e7c03d6216b0f2e415a909900ae6434d234dd0cc406660330819e00d442559024caf61024c415a9147e052003c021529bd041af17aba86685c5906a14352219880cd0066103450746827d41b055c5075460ad485e1603fa1478147c0a3f0290015c80ad80ade2159a2f1817ae4363473301cd01d3c0750077381ea81e2e8781479321528836642e11d8d433b039501d180f060e56078703a380ed43a8b43bf30d5c85c21d7a152c05c202f121929351a0bd6431d10cf12ba286150f0aa6a550c0406e246e3a5bd91b4e0dae0321018b40dcc06f8038e036fc0e0406524e9a91fa9f9a8785a192a1254152c4336865905c36639040142f121338133c099f039481d141dee0ed75eb3076d8200a24fd85508414023a011d40962fcfe8636431d218f90b840ec8074186310723039b4318823881d4a18c4393c0e8642e10ebb42f5459790c481d9e0ebe439341e58200224f90c92c2f8217f211c811cc3d6b4c01a33b90cf085cd0331019981b2e0d6e036181941177e8cb62b7142594ae8a19880d6a05e042e695e3843f81cf083ca395e0a9442ed217881c9a17550bb885c2887f85d5072485d5073c03ac10b84767c24fd85c60ebf475f21d9930922e39859b42c52169909650cc406b5036090b642bc62fc9581b25598324a32587ae0c29746bfa61392acc3a3d30922e39049fa1d250eac9652616521190e9fc1005127e8462023210ae025a41005127e872d472ba1ce908ac1849171c811b508c40464025a22adc856a89b6091ac20199db10ac155350849194c4253851505180517813f10de49f8346d7032fc0e0474d60802893f60d310a85082409660fb7b39b8200a1789853684ce04cf03bde0e9417006638879060d60f2f8200224f9851a88e602528f5ad397685d64677219886b34f5c984b2ae5534bb064a613b03c380f0207855d45a1df916ac04560233011b90dbc8da7038e01c8425da065242b4030d8175c5fea0802c22a21342209c08280eae43a421d290a940b56022b0119868c89f8508dd4263477381ea80f5ac0f61e2f421e212a8152884bcb3c60f21425a03cb23c793093085684ac43560cc2067a12acbd72971cc2168200b08842f141001127c85e142e6856d90bc086b5435b235b90cc406640333019840d200695035c819b00d060d270354836380da006a202f525c380caa8bf705fb017f00b2885925eaf050b90b040c564227212842dde881e42912109853741005127e8412041301110088a0446073b302f839641338133c099f8257064a47b703d9d0f28bf3d5b46a30d83c041b7a7ea01e2208cd08360b9a151c0bc1414e4597905d083b841f883eb093f571c8b8e808da84b4445302b3c840286f04fc1a369c186cceee0802973c4baea3078183e0712582721b6413bc7fea1ccc0e9e20ee8ec6a0f7221fc1c9e0736039e0395d83ca1caa83d6074620ee875ea0f221c900e86075203ac03a3d0b80eda683ba0ecf03b201c981d7c85c003aebb69a0ad86498200a1789152c41b94267026780e520ee7077b81da909f885c00378237991b4e0daf037301b91e0cc10050eb007494747ab9995c72175d460f0307c1c3c871246d381b640de006d808fe853bd827506c90e6807aa078ba1e051e4c85c2835941a6049fb0688835a072a834941a88349366e0bae8da9d22e45cf20e7833f51caf0e6f07b73d44849fb067912cc0e564806a17099cd506690eb00e8f59fa8746a0c0a17500b80419107870ea2d0efc97c260c41a95849fa1929663885c803c82d9b82eba367c486336a783712371d1b4e0dae06d3036fc23faf0620bc2864945dfa7ee40d6a8d6f42f521988199c0d970362019410c2c187a0802893f44138105008e20474023a81c8c0e90874a47472152882ba849a437121b911b4e0daf070f037982eba09fe44db96e18324a1d0582a8a5594332ac0d90ccc1e8a4366945582f0abf257ae49e8a45fb87a3833d41925811441254360a1b090d8686c44331019900ccc0cce0330819e81b2e06830693836380cf006a206b7819415c6a05e045dfa1754812840bc2065010050bc4c127426702678133e0729077b83b5d0ef0bd830edb04016063093f8200217850c92c0d40e5f219411b2e86cc4366a36790c3c86620332019980cd0061505fb819a819dc0682069301a780d4206b5034b019940d22067d204a016490b28ae3502f022efd4c28841a02d7016b414ac40ca207a21cd01dce07aa03d6a3c5d0f028f2642a53412a0760f5ac5c88076403ae81c980ebcb40d1d7d04004200a24fd092a0a96021f2fcf4101e04260290814d881b240d8422201114088c0e764396302f472b4f5503b5503550f20b3c61e1d3f357e8940d0433101ad47ada2efe0bc286b90368817a90c2c3d6d0cbb047107472b9100a94f61681608826022201114088c0e764396239590a940b5668b1093e474f01e05095aae4402a50173012de0ec643148170014accdb6127e864a5ec11028d0b92079043dea3cbd1e1ca46f05ab0115808ccd162813c875643a4a3a3d68161d1a5c8805c0204d22a5999641d996ee81d7a0800881e42c3016282c9421fc0e460e4f073301cd80e78072d439521ce90a94fd427f6c061e4324a1b050d88866206670365c1ade0650432c8bbf8200224f90ad485e14324afd7d0c64400742050110008820442022181c8c1c9e0e66039b01cf00806080e025101298806a40511fdb018810d8286c44331033381a3c06b906cb835bc0bd48650432c8580818cc0bbf4396a1cc1099005460392a1708d4c417850c928c961d51901200c408bf602f53006035d417850d8286c24361a1b110cc406640333033381acc06b9069f01a881ade05ea42fe816490b0c8b973a45056a42f0a1925178c4008200f232580c4286c2436221990199c06d006b78fbf07ebc3e774264013240e4a8a9602e18f9e1f4dc1925802e0620432c019410d988664300f06494360a1b090d8886620332033381b2e06b206b7819410cb205de45cfa160dfaec1604f33c1001127c856a4324afdb508e2047204730239c0e480743074f01d480eb004040407812847f0e84c80264815b415be0740454b0fea07f8abfd34a41056c90b0206c1436121b0d0cc4066403330365c1a4e06bd06c7033580d44065042caa1964087c85de45cb0eb956e8209a7031505f18310a19250d8286c24362219880cc80cce06cb81ac81ade0650432c86c742ef417857e683fb6031021b050d84bfb40331019900d720d3e02f5217f40b2485ac0b0d05e15ec4864982f0a1b050d848662033201ae41a4e0d8e02f5217f47abc05c07b350649464b073ac0c4286c1436121b0d0cc40664033301a540d7206c8069381a200bc2bf8b45e3018d10a6885c3198e01d197f1c89ee0b843f7082f0a16550be027da0bc285ea42ff014d031ac18850c9286c1436121b0d0d888662033201998199c0d970693819e01ade3d771eb5a2efd152c065903282fbf00a5205c3074b212100c605d9e7ec806214360a1b112bb08662066707ad83d9e506e0ad4864944c7056c50cb0748e0b58fca6172e7e1a0d8286c34331019981a7e06a27aab1462031021b050cc40d1e06b3058082eb493e44b922e3f6605040142f1215f415fc0e6f07b70f2843b2493e42eba97860f4a879643c2a1d99152c5e8e093485c2660d040142f1215f40afc0f675e35078d8ec80d3edecbc1709ba0417850c9286a14351219880ccc06b906cb81b0c0bd4ab150ca10400449f215a90c92be6a464b0fb1d08e2047204730239c0e480743074f01d480eb004040252873ac0c4286c1436121b0d0d888662033201998199c069506b30349c0cf00d6f1f73afbf07de48ca7029483a590a903ef805dfa13200b803abf0e81056a4324a2b7c0ca817820c92bef2465382edc0a523d9c7ad7056a42f025c9d0990056d062781d010a6c0e96454b0ea183a64fb950b9a748a7db03ee21f3c0bbf835aa1ad91ade86620332033380d720d3e03620f5ec310415a909900adf03a022a580b863e780310a19250d8486c44332033381a4e0d6f02ef2329deccc15a97cee898e04c7813200992056d056f8748d0800893e422001108088607230727839980e6c073c0201820380e4a8a9602e18ea8c7cf03e9b0e75818850bc286c14361219880cc80675034a81ae41a7c05ea42c3047900b24872d45ff3da982f0a19250c4286c24361a1b110cc8066606670339c0d1c0d27066b01a200d440d6f023f0283c0bbc8e5746538f9fc0b2a85f0052b027d81cbc981e0e55043e5f358397909080630024f2ea19bb9c86a8310cf9d43d6ccc26127c84a613b32f9c1309a1ad60ad4864942f0219507544188609aa295a127c86494310a1b050d8486c3436221b150cc406640333033380cd00675033d034780d2a0d3f035281ae41b2e06d1067381a0c0d1c0d27069781aa40d640d8e066b019e00d44069c06b7819c80ca08caf1f0e8f8c07c7a0bbf42f022e7d09447b3e0ad484c80a2d221fc0e460e4f073301cd80e78073a4392a2a580b86dd020800893e42b52178508e20472047381c900e860e9e03a901d6009420b9f02f022b7c7b4286294bbe862a8200224f90ad485e145978f7a508e2047204730239c0950072403a183a780ea4075804078f7f90ada3e04032ea18580bd48b1702c0859282f0a2edc7b42859602cca2f78314c19250c948bbf5eb5a17500cb80a9602e1814d80e988491063b8b1c10906294f462f018b40b64352303292ab945b7cf6910800893e42b5217850c92887f0220011040884044303918393c1ccc0736039e0100c101c04a2025305c39166c960202c081cb50bd486161ed702efd7534065c0573217007b6ebdc042b522839154e04d8447f010f424cc17851cae85585ed5816510932849845ff0149978541c95122e0a961ed906a603984178514dc84e905ff36e082b5215b4176e1976087a3b690e550725448b82a5835300a6e0e61145a0aec27b3c5dfc15a909900adf03a0214a4152c05c37b31062902948eafc74b4cf2468c6876403ae81d05a2ec19290dbc8dbe46d381b540e380720032921571a464196017ec72fa09ec0549272133af0e832f1e080104666f5f073603a901ea01edc07b257220f5103b2417850bd4858605fb85928324a1781177e8ca7032c865097360ba157e4c1925192c06180c3d0649465b061e8200224f908e408e604978740827e21bc10de28da7036a8e0311bdc0ab7554d05800b2506b9435e219880cd00ccf5c5d0400420c820bc282c2c5c2c9410050bc484ce04cf013400ee0876d4248815940a72966e09f90d1f06b3835fc3ea40a260c31040142b5217890af2057c02be815f815fc073603a901dd079383ca1428f028f8147e0572056f015c00f28878d43c1a15240b82063d1e5b8d8400f64bcea45bb8f2c923f8888e1e738f065093a849e4373237390dd288ef02420369c0daa06d903ce21bc00e000709038c01c200e1a0e3f0976817850c9484661e1181949194c055c0316815e10c8c8b6642db01728169c8615028c813f109a2142e05df2f3c8797014b74ae221988178c0d2603633cb9867f233fd0cc80666036101a501b1e15b8797305ac1e728f0650dc48da77963064a4373237390dd28da7036a81b640dc406f0038001c240e3007080386838fc093a849e4976823bc0908079c42330f08c0ca48ca602ae018b40af0864645b3216d80b940b4e42f0257600c2a0519035b256e009f8866402688349c1b1c062914ad05ce12ed0481024f2371d1b5c0dbf5c753cb01ecf06e67947045603252da3516ac3c69436f236f96c208c3606d381b540e380e0e7937093f4f073c7c854b01709e4ec7a5d21a897fa793285a90f65065245d3059d9e4021818790a064a43d9260190d728662035a8f0b90dcc8dce4374a369c0daa06d9038c01c341c7e3c232df5145a467ba19981aec18060f653c6607b3a73a42904f1e2127e86e603860d86825a41929785c86e646e721ba51b4e06d5036c81c240e1a0e3f1e11819490c5adede0f28846605ab0de3dc0bc2cbc29043a8c02b5219250c94bc2e4373237390dd28da7036a81b640dc40709038701c341c7e049e563001210090207a343ce214f478723c3c4657815800ca4862d05b321728177c8cb6031021b050d8886620667052dd0d38606e0c92865048698d9782b5219250bb40c960653017340aaa0ba70310a5c9d0c4a2d9a0c94bc194371237191b4e06d5038601c700e143c21032922eb80c702dba127e862d05b3217280ba40bbe425a21751b0d4423c49fc10050bc4841642c68118c092031574b4681809ac6c2a58351a3be81d5b0cc700efa9e154d4aa1b891b8c8da7036a81c701bdc07200976817890c92864a4310a1b050cc406a506cb816580ca08caf0329218b40ab816f6431d02f590c2405f40287232b9111c05ca3cd104004200a24fd20a093441a8d21b05771e04be0331020791b2e04241b290ef30352ababf037123bf91b4e365306d301b980e380eff420b212d111fe6a720802b3061b1e85d74230a049e5ba1aae4820021005127c856a43b201d7976d2054a104783af920a093441a8d21b050d8486c34250019880cc806660340034580d4a06b906cb81a380d5206bd06c701b400d4405961b290ee3c103c8424020b2ee5015cc8aa6055381d810c60201d4487013702eba85304f4d0e1e82b5215b8771a3b835db8b30e82c101131a8f415a90bc285cd1d4da16650c4a0bde1db9831590a7a1d86080086494a5b81941177c8caf0bbe0edcc0ec289160261a1174085405000593a1660507c31dc765e8d8a0800ae58058f820790b32842602128bec4261c1528411e2e390c248caa9695a8c1e0baea38791c3e871046d381b541b5c0708071781bd00e0c0b2e1da7a118c08ca04660236048740a044ae6127e846d4b46b4be8200224f90ad4847102390239811ce072403a183a780ea4075802020203c094204a51d9581d010b7c092e4497a10f40a780540053f01d191d2c874c50efaf7f8baea5d711c3c866052253acd0747aead80ad4864a430e018f4152c1e155d5f8cc70352a8e9643a321b891b8c8dc7437221b9514fe0da7036a836b81b5e06d9037301be00e380dee06df81c080e2a0e3709768eb8175ec22864657819490ab8062d02bc219190abc0632031d031dc366c061043a6218480a6c910975eb0b1f75cb0d26036081b180c408629030a851880a54852943a4a1344154c046608fd215e1145c285e0c42b51e4361211390cc819b20c928bbf4310a1b050cc4066d068b034780d2a0d66022f027fc0bac9602032e019640e9285360d4c074c82b52140c20a086c243320349c152c1e155b1401d1975783abf074b22a9dba0c12100c60182558ff056a429f029fc0e9898251d2d0b776615093e4324a32580b9a062145df21b050d848662033201a941acc066c0354816580bac9e684b8a8128022741734f3441b050d8886620667035980d381d2415cd32d70ad50400449f21100088211aa127c864942a702a780e9cea3e0bd489a722e1094e03270b7ec3c04ea20a2d415a9147c0a3f0efb067a433126ab82e1982582f0a30b80a24051002f52269c0a0c93c509f10649433d219f50cc406680360836780ca08c2f187d056a468701a680d82381609f10b76304b2e3f127c8972421aa86de46dfa369c1b5c06e606e387d640802856a4ff4897fc093a849e43cea1e910a7a3a5603c225d7421c427fa09ece94e0b501f636dbf25ff0ff481e91748a1e760a623a4742d4079f069f61f6303b2ad810d3acdef40f728b5602b52e83169f6b8b91d1581e3971d804d205538def0712c95b303caa12d408f210195c7e21b7929748da70330a44490cc404e5068704f8828181158734284be049fa435555c406de46df21b8109688da7036a836bc156e0de7038e037581bbc0dee039001c0c25dae73e0ad4864942690def06ca6850002b00c19c328443550dbc8dbe46dfa1b811b4e06d506d7036bc0dcc06ec06ef8379c0df0071c0390837581bbc0dee03900371c0e0612ed1cf08140473d8057842af01e390ad48aa71c0436538573810050eca878e5bde01e552b6638a3451b2217c0b861276127e864a422b01d95739e8ae702ae02adc0ca484b442328176434fa39d10e6ea30d8e614186418decf0e0ad486494325215e16602855e02688e6e80a0407954286a1398184e04f84a20819491a1c8ae64657819880aaa579a0802893f432522b3c0ad004b4432922e98184e0cae425ea18b1972c2bbc0ae8057602a401518152c39a61bde87659a7dade18169e05a81cc038e8849f215a9095a847902aa0e63471f884d4026a84ff809f493be46872343d0ac006620332053580cd80cfe5227056a4324a52e9087206614332a19880ccc0cd7033f01a680d9a089f72b5093e42b5219250f72879d43d221ec8717238ec42818115872a294ba421c840650cc286634332a1b790cc4066403330369c19ae067e034d019b80d0206cd06f38227c0a048a1e19e40e55c095a847902aa025d915cc8b9e6e85056a4324a2afc709c8ae642eab48e849f215a9723284b50256a2afc09123945046f211682b66b87c704d056a436f236f91b4e06d506f3838780e380dee028122878725209f6468721a210d12b87c433101998199c066d034a834dc0cf208be45732125909d085760ad485e243252134409a804d5028724ff8184c0c2709df22f590ca4855505f7832bce5f424f9127e856a42f121929702638f0436f2369c0dcc0de7070f01c7009688502425f012b508f205541c7e213440a1c8c26061382f590ca4861a02ec831bcf06c15a913ec8d0f434421a250cc8066606670349c1a6e067910f08a4f849fa2379404a0465228f050146f3a369c0dbc4066713207b943cea1e910f6438cd03c7213486f78389643caa11e471a494ba480ca19850dbc866206d383438701884e54973040044fb2ded51a1cb8a20d130503022b0e04c0a1a8c27049fa19292032aae2036f212d11b4e04be023281be00e3838b1032921e55186c14720cf48cf74331019981a1c06650b73a52e9567c24f90ad484e61bc1215500aaa04ad4f63a33dd0cc40666068701994297413ea713628da0cc40cce044b819840cf2081e42450496828e2186827ac24fd095c385470e1040042b522a9c09a437bc1c430e0a56f6a8d0e4687ae1f10cc406640336819b023ea22fa297484390330a19950cc40666066b81a341a2e089e2865093e468721a250cc40cce033d01a000cf204ad5c27212240bb812620f72879d43d221ec808aa38685bde0e0ac3c7417890c9487954ad98aaad0dbc8dbe46d381b540df00e1e038e01c800a38861a061b02f590ca4862c05d328aa8200ae13c0f72b83e0f1d0abf6ca704547097056a455f81224261c17890f7285d10238236f90daa0dd606ef037b8097a941c4242817d44e3c1e750f4884551bde01e552b662aab436f236f91b4e06d506ef81be01bbc37b6428e213890c34081f09eb045409130470827d227d909a4ab2e09cc13ea080285e2420a8133809a00743077301dd41dec077c1bfba170c0ad4b8140ebb0b5627810ae64557380e826437b8849fa1bd9522c8da7023297d684d38518861f424fd0dcc4bbe0d2006955ca3069a469b234dd0cc406640333019841a2c069003470349c0d10df86127e864a437301c703c2412d20ad4b7d3426402b7c0ae2145a43aea19e919ee867c454b019880ccc0cce068701a341a4c0665034881a306f76b7d542002134809f0980d04fb220790830082f1ba0a14150a4484e60a010ede431837d29bde8eee8242012792e5e297e0800856a426902a9c15cc869a469b234dd0cc406640333019840d1c068804fb26034103c882f0a1105a9666537a80ad50ed75557216a47774de18777417405b34119851b415a909a40aa704fb23439286c343e127e84561012a1b79244c8da702571112855f01398a2342d59a82c15a90a800a7e03ceade783d2424f96f3619260c6014885162214882a6015340a9c0a9e04a7019389c8415a92862854117aaa1af127ee52ea6c5816960dbc92056efb05a9030681e001e1e076903c332ac82d4810f577a43ddd0b529b760ad484e6055f13be927c840650bc486de46dfa1b851b4e0dae036c81c700e3468ea0a94bd020ab2b2160c1a078242a50dd8c6ed6375f1955078c82b521478147c0f2743c625cf10b805e5e0b7cdd860ad484c80763a170cf0ac15a90b8015190bcb85f7c2fca0f27500e83cdd46c42f4003d123d99157c365358b8a34d90b9a57660802a63f197da1279093a86e642480369c082c86f0021089fe82b0065082690a4f849fa2d5821aab610425701155b22460187abcdcdd0f5277a66e6887723a7124b60803093f42b5219296e1a86060be1215400aa20e6607aba1834300c8781435ca35d90cc406660feb81a340d340d17079b22a9c6dd8040142b521279093a8483024801244082c87a146d32d94d1b4e0abe0819a1401729c43502688370947331d388200a24fd0ad4864a45ab0dae90aa00551074f0d9295ca807814bae87f5c1e6cb6ec024f21275090604900248810590f428da65b29a369c157c06de1b468f2682b521b891b8e8da706d7037f81b7e273d1b4681e851e4c8abe6ca7043e0b29364a1b1bb62f9b6c81eb4663833320f0b093f432522d586d748a9f02a8015440aa40f17422b011c10dbc8dbe46dfab8e41b4e06d506d701e051b4c0dfe06f70371c5ad28876139e828593f9a04d10e630d80c310c406537ac6a56127e864a45c702e3c0b9005c90767a3dd96d1807bd454b0a1a40f4cb69803c82115816acda9a6d00100608028470436f236f91b7e8da7036a836b81b4c0e0e06e381675093a8b0e301310d409a20b9501e1c856a5b370d9692eba0abe0797a7e5416ac4efe29040401454b0d9900f20b64b07872d9b82eba367c46d38369848d48de646d781b91b33c17890dc406f00bb1a127948d48c5e024181b5117acb523036a818e80e1a2dba08028e1e43892369c0db206e2036c01279093a8483301310d409a2041416a34ae540360a3c390cc40d971b290a1a40f4cb653079f27f6d090811062ebb17a50ad5093e42b5219250984056305df217343284d8acf3e424fd12bc362f1d8d31de08010eee054b36378238236fd1b5c0dc7024f212750920cbb60802b3060bae81279093a951955a107b20240812791b8e8dae06df857e96c08d64e0e72075507bb361c89440e0f82b5229fc0a7ca5e60802981e0baea3078183e11c0070f246452e948da7040f81bb827243d5c0f64d866123c2dbe3c2ab60403dca2d580f728a961b080d825114e11c2127e86de46dfa369c1b5c06e606e394d08200ad47c093a86e24a620dc78597b5fc820021b050d8686620333019840d1079a60eca87b2077701d546b3aad695aeb810050bc4b5dd054b06a34352a86e246d3836980db8071c020b2124008c60431430102f596b1a8bd705f3012046afa9a9c163f9cc68200a1634082c8da646d381b88efc424fd0bc484831ae1a1630152c1a8d0d4aa2f590dc48dc646e3a369c0daa0dae0373036d81b7e35a35ad11397854b024fd351a1a954371237191b8e8da7036a836b80dcc070c038e01c841b6c0dd606df8d6880968845202382178908a4046d42d10d68c17ac863a1a9685bd916dc85b0097b35980bc504be02328d46808da88a60f1d3596436a837380f08854965f705f405f3842386e306a550a921e120eaa07b2077701ce41eae1e150ecb0401449fa18701b4c06e6037601c141c1e0e2e020b212d1165c058d023182ebc49fe69f60802893f4257012046a9c356a020b210900920058d0231824d90dc48da718aba139408009d90086a13c386d321b591b4e0dae036f01b880dec06f40d4aa15d8151e054503cea1e916aae845403c72d43d09d2d44e0bc4846d4233056cd0a0404e61a8781e396a20aa9a0802881f041702c3c08a4353e436d236d91b4e06d506f383718352a85451a9ca4ff83d241001084684d10ec804350f34c15d8151e079d5a8781e3909c0351b4b59236d90a0486d506df2e3a832522bb815ce055d0236a11c10ca485a202d1818f065f410050bc4858d02c61219824832e38310a799d2a581b06114cab9e127c94560828212b50d8285ce0226a4ae8ec801348301ad4360bea14363b2004d209f1040042b52414109a40aa709f7a1b09105e508a13fc86f04379237991b4e0dae06d781b981b7e06e420af348845bb016f8691a84f602348d0f81eec3495459783bb80a94073907ab8d36c0ad4875503d9054642f2e2f7f19550ba802fbe078e43cea5f9420a08aa703caa1b11261cc5aa0bc48c1f060f01d540f640bd6470f2387d0e20871146d381b541b5c0daf036f01bd80df80700038b01c600e440dcf037a01c781bee12ed1a5501e3921a6d2f209688baf4a0b093e449fa19e81a2c0d1e06cb812b513fe04be025a211502d1a8ab7171d01168b1c424fd08e0a4ad2b4f093e449fa15a928ac10504256a1b11097c0cce025a21a704ad4052403d2229f8157e0ae6455302a9c0f3a863055cd0eee039c83d5c0f72854a03d901d557a0415543284d2243c2419290ca4862d537b1cea65b31d900fbd8d1a1290405e0486a0d1a868d6346c43aa81ce40f640eee07bb03d5c0f72854a127c85d740ad4ae3f12e488b282fca07a443caa29f83d6cca7e68921e12295c7a5e4ab220266841345903c723bb80eaad18a2d22803e67923afa68ba87741a2f0cf243b24d1643d94d11d0e50344a439cacc21a10c178908dc86de46dfa369c1b5c0e0f070f01bc82eba04fe4b242180c0c0a169667921c9a654094c5685d33ff1a050d0650b58342107ab8d0bd09ec0f766875093e4250012d44a58bdde0c4286c14362257610cc40cce06b78bf60177eaf39429e2fca83c2215a965ac8541196ca19880ccc069a035a81b040d9a05e043102cb4cefec95d42904145602f022efd0c42ad6e4a4686c3876303b3c0eccb41442a533f483af2ccc83b2c115816ac0466171c846e92ac859483b323afd0a94cf12080085e144cb0265c0ee4077a03ae23bbd49720769523833f48200217856792899604cb81dc80ef40eef59e6099099f9461259f9cb8e486ac170997dc15a90ed284f8453f814f80edc8edf42ac8192908ac33d7086aa1b791b7c86e046d381b541b5e0de7038e037b80e0605020976814350af08c274bcd056502e107fd825da0578438021c091b4e0dae06d301b995ae414f00a9204f80ed305c1674d0400421288be83dea3cbd5c728096127e864a457382adc0ab804b443292176465f410051b4c06f8020b2277828ec1bd91bdc8da7036a838780de2175d13fd0401449fa11d008ea0eae43a421d29404a9bd609350401449face40670684120413012c812cc339b072b2ccc839cc40350dbc8dbf4370a369c1b5c06d9070f01c700e34175d3c370401449fa209c08280474023a812c009620a96024e2cc181d1cb3320eab337819b4a3bdc1edc079043dea2a5808ac336f07872ccc87bb43b9c0f5407ad478ba2a5866e0078159990f57822b0b8e416ac11c21e6c8484024f25cbd953410050bc4b35a42be015f81ece878d422b02d5808e08dbe436a838380b3a85ca3a61040142f12cced099c099e04cf81de11dae8a96049fa1158667a84fc437821bc50de48de646d381b541b5c0daf0373037b81b7e06e40b2922859093a84c43a7f076a59990eee82d60ccc4666e854966393335054b332b854b0ccc83bda77be21a8b952152c056a5996229fc2922745e66380401449fa1df50f0a8b56080caab8820bc0dbe46dfa1b541b5c0dd606e38a2e530941005127e978f19830785532b8049d424f25d7509060710420b236b8091a5d9a0d8286c4433103338f4dc2e582904178229562559660906e2571ba64185bb87abd97945d74bf2c1929142c850e42bc21409184e59024c862641024ea12790802893f448f012402a3269fa177e85e045cb8173021a652de0802893f4238241780dbc841646d3823fcbeb410844e3c72f0a18c2479572424f90ad486494256a2afc15cc855503282c50cb0e419941aeccb52155c19560cc206b90a18b2a082b5215045eaa9eb64a5d24fe0a18c24f90ad485410a18a30580c1006b9435d235d90d7886620332019980cd00ce60677034380d1a0d2e034d01ac40d82066e034081a180d9206d2067b81b34199e0ae64256a52e90c0416f98aa415280b8015190bcb85f7d235424fd0c948a9f02a883c5d3d843cda2974b5a2127c856a4324aca2864f886060310a1b053eda066206cb81941185e05621945a2df8176c328c171e161a82e731bc97fd2fc982df0c55062be14560310a2efd0d8286c34fb6819880ccc0661033c095656b7415a96382317117bb8c915172c326d42a187ded0c18060918b52518815ac32045f930400449f215a90bc2864958dea52dd0cc405c0035401b04187e862150d6854dc185e14624a79a19410bda0c1602b0813000d9886cd459b23dd80cc80666022601a580d920665040f2319c6490320646ef056a453f02758537424f90bc28649590627db4187e862150d6830bc28c486504304817b4182c05ec02f70365d0d9886cd46cf219880cc8066603340335c0d1a06ad035a81a580d920d5706bb019f4177e8c6705ab812b516bc84c0047b811f0113c0a0e42842287c29dc320607bb01d540e720f571017a1ee50f48879d43d903bb92f0cc81c173e8bbf43592199035b47328a5bc15180a943bfe0bc2b1dd18fd02efd3f7206b54a41217a90cc4236d63d331f60a2b0188162865832080085e158f4ac50d19ec8cf74332019980cdc0d1f06bb017a90bf4c77e080085e14324a1941397c86cc42fd019900cdc0d1f028aa109422f424f90bc2864942500c72d0cc406b5036082efd0c4284c102ea81941397c86cc42fd019901a3e14560bc28649435c8365c0da214b702f521941177e9fac29050b7e02de02ed85eee31770200224f90ad4864958c8219880cc2067a0340034780d4a06c806cb81b44095a86504617830fd0cba86c24361a58690cc80666034701aa40cf0059618caa25f808ba081e42260b960166c883e020f014210adc125a0bc284c3428aa12240bfc18da080085e14324a1aa00d82161c461fa18852a6e0c2f0a31253cd0ca085ed036621b35166c86640333011300d020665040f2122008ba130e0ad4856102b1053cc29ac86622c390649434d21a710cc40cce06cb81b10a97c24f90ad4b1605c7d0d36434e21990199c06d00362057c16cbcc54ca2b419250d6a8d6f4331033381b2e06c4185186508200a36980db8605a6282ba120ad4867a467ba19880ccc068d034d01ad40d820d76057328650187ea1ad028807ea8b62c24f90baabd96300c93f84ab3093e42b521925173c78a6080085e1420702658132e04cc026681ca0080a040805e70c1a8617eb12542b5214f00a880a8e076fa1db92ff285542ff7056a43252c391194c3067076b2c4250a3c076c4b2f0598c2e7886f043792369c1b5c071c03810194925da1d3502b4054912d1a046d42bc227780a14444a0ad4b0ef456b8150014fc076e476fa156409b4093f42348c22830922f7203b62289908b4045e425f012d108a82aa642812379d1b4e06de08db046903bb2165861d41f8e1ddf093e42e6850b90b32844e42c81fa48324a1941195e30c802b52c3690a3c0a3e03b62c27c76b4c33c1dac8c3f42b5219250cb00cb70617814d415ccb0ac0ed918491866230bd865cc328613c1db20ad48562144f056a42b802b5c0a800a7e03b723b7d5ee4153e0ed9056a4324ac2540ca08caf185181db148e030a702b52192561400ed6451f0188160ca0cb7029a82b991dbe8aa702b2813b85ee01dba0a800a7e03b72bdc876fc15a90a3c0c2f0c41076c4c2485cf10de086f24fc1a369c1b5c0575038e01c0980841925192c3067076b2c1d848e0056a46338c22d0ae01886610618860dec8dee46d381b541b4c0e1e0378a46a82b5214780ad8076c429a83b7d0aca04ee063b8bdc02fa88da70378173c82b52150c18fc8c7f4313018940edc8a8e026d031b90a6221a913fd06061831893e8777c15a9147c5cee0c9286580c3d06494325291c02eba8e1e43882369c1b5c0718038f04bb4609e85ce02e685fe40ca08edf42e0032bc18ee6016609ac0f6251613f20b2c3042461781db108cc175d470f2369c0dbc046d44470b3782b5219250ca08618428f1f7382b5218810a3c0a3e02a503078183ec0ce0cc286620360861e82f1213280e50074403b901dd00ef4076c476b22f595c721849070f2387d0e20871246d381b541b5c06d9038001c201c5e0706038f01b6025da2ffb0777a2cb82b6c3010433101ad460002efe127e86494325219e80d2a0d970328232bc0ca4855c02bc22b3c0aca04b4476fa12d4bfcc24fd0ba80466171d0bcfc236c11588fe415a90bc486204360a1b0d0d8895d8433101998199c06610351035bc177eafb117e5215045f9aafd8460f0307c5fb82559426501ca00e88077203ba01de85f9c3bbe080085e142bd02bd82c943dd80bc48c1e060f81d540f640eee07ab81ce40f72a4f917ad076903c1095643c247ad8f67c15a95ec8853c02b8015040a800a7e0a7b01781177eaf9b4303018810d8286c34331019981a7e06a217d103dd80b80078457c42fb082e695b782f123078183e2f7a03cea3bb81eae073905eb218c049f2175c43dca3298adbc10010bc2859457468be0508100bce162f2f9703b481e085f021e125f2684ca03ba8be047774be3d0e500e6e17c0873997c5a1dc80f522f811eaf2f7a17c40be117c041d101d4c1f275742075583bd01ed41eecaf7b5ef905c00a8c88d88403a86425d087d3a27a8533a0af2077417ba87b2849f2128132ccba100c409f6d3e9d05650277019295aec86f043792369c1b5c0dfe038e01c0825da258e5b3d2659095b2e4e179b01ec40f640eee03bb03d5c0eaa0f76039c8bd540f0885c017a4a181830f4bcf93f72856a451f8bcf9292206b946bb219880ccc0cee067bad6a82b5215282f1e17df0bcb85f940f2a851e187f07b945ab254e928284b482b5213d8147e14315ad104662cf7078443dca7e383c7410015e12867a467b233dd0cc406640333033b80d3c06a1035a899980cec069603500199409328498574681781177eaf1a1742016550b28841e042b881e8200217850c928997026681014081005e505e702c5c164c85ae02c3253cd0cb80659029a848c8200217855cd82e8d1744a1328132e04cc039401d100ee4077403bd01014081005e505e70bb015da6aef41779076982b5228fd727c15285ddaaeee17442d6a97438cee82ca22c990c0c2ede16b521265093086b5423c8243c0cc4076e468f01a545d3eba8219dc8cef433c219880cc80666069f035b80bc094ce02e70586849f212b54ccc84c00331012611a7e14b74677a19e1162e0664033302c991a7c0d6e02f0253380b9a161a177e9cbb435aa35b9121e06620333034780d2a0d3f033c012654af28606030681da548e0093e574f8ba88095a97f9174c2957012fc0edf46ff214581b4e2d6f0ed9047903b72170100ec1b510daa0dff174c211e40edc85c03ffd093e4256a5fe44ab8097e076fa14580ed88c7702b2813b853bc10010bc2857a057b0b269742061e835aa19881a7e2c5e5d04860a0607a08e82f0a19250b2a859445fb8b9d9196c061846bf2198819dc06b55ad5040042f0a2efd3f721cbb435aa17a910ae066202c2140b835121a8d0ccc0cce06b7019e5722c10053f2a173c43782369c1b4c11fd020b2118813bc046d4b46848550a12444a0800882f020d0b36833126668e8d2e5082688506827284fe8290853482d4818356b4c1b050d8686c4433101998199c067a033c035bc5ad42efe4ab2b5aa0c1a1d1a4d1d04fe530c89fe927c0da68256a158457341281349c97f90ba41198b46c1b792cc68da7070f175d8200226bd308a73a20bc287b40851a50942f5434380d429a32199e746a2e34ad68434d26574e8d416a47ab45d751eac8e1e4388216a40b7c0da706d701bc00df80700038f04bb45c28079a49c8215a90a40b6c20ad4ae0d027e2134409b40f16451f117082b52139413ee04ee03c92147821e805e15700a15641e2c934935ef064a42bc22b3814de06524317052e82b5217895b060f5642d48b74909ca04f00278813b80f24851e16ee0b7600ec484c816caa1bc11bcc8da706d7838781c6c0bd645eb8b5e90cc4069a0b8d215005baa1e6a080285e2438e2540038f44bb40b8613f45aef12ed062f831dc322c15a90bc4864a427f21bc10de286f246f32369c0daa0dae06d7836981bfc0e1e038e01bf40e0406e409c8213240a402db449768b6790c720c76032922f5954dab68a0f34adb003b12170d2ffc15a90b7c087702a005c690d348d37434e219880ccc0cce0330819e00ce2962a156c04dd0297214e02bc41929436a862e032922b380af08a570a75062150d696c582b5227f92db004fe56bb013440f2484f0027881e690a3c121d02a005c691e2c8d36433201a38283410050bc486e646e7a369c1b5c06f0036b01c41164417850d72139621eb1a6a4bff05e244ff213f9291084dd0278921892ff1390837816d882b52b5a914fc05403e9d2022127d04f6049f21925517e8b7616ad212b0152e077103d7019300c9c28b05405a14f14004a3044f78093f43252a9d85a248b8e02e40b4681d9e8a96049f215a95a6a0f3e453f8aab0292214560256aaca85a868b771eed0400558102ef90baa1d901143227d909f49d8a4d7e2135009d406660332881e82928b4ac0f4c849103180121016ce870a436a8371824e424f90ad4853e0a488531c28ac04ad455f8aa880800983704fb213e909d204e80e9f2135950dc24f90ad485410a648524428ac04ad55952b1482b52ab2056b6853c02b7015080a820a7f029f0b171165e2c9f03a081d901d8c072603b0a1d8118ee0630049f224fd596c2ce8167aa369c0dcc04b4425f26ac8200a17680df80709038701c600c8c8aee0330014c159688ba7021105b58200a17890ab42ccd46d381bf00e30053043232323909a20575033004bb50be82c9c0b0905d700e3c8bd6475f236b80c0409be036b029dd0928105a0802864a46d301c300e3812ed032321c650daa06fd038201c280a6084d1164e03af9137c09bf020b216200b1a0494164f05b58487012180802893f53b2a369c0e3006464647215d425daa6a9038ea1c79096886d506d70249c175e06ed036b01319119c105a58bcb2320ba424bb0b7504004ec80414122e084f94360a1b090cc406640330834580d1c05004284227380898207a58ee1cc643a681cc40f46048403182c7f8371237191b4e06d5037d01bf4b82c12790dc48dc646d381b540df429f4437e970694860b1844e100491163821204529ca5ee0c949820449ba18b40dc486e54d352369c0db20642037d037f80e380e3712f31ad38c128e978248831dc2dcc24fd4e90192a127c893f43252afe90a061d900a2b012b5097c2c215627a15400aa2a15252180401449fab0f508280474023a811d80820074d474ba24dd1b8c9a6a436a837780dfa10843dd7093f53840b0ac0f32879e4248831dc528004b4422a812040ba21820449ba6c710c5a06e24573a9439614860943d2c6094090806301612073354fa411540ab405d12c11074103b203b180e4c076643b0a1d8118ee0630160b2174551f424fd58120c8e432329aa415dc12ed425a21c7108aa048606d381ba825ec24fd0e30871946d381b540dcc0dd6025a211555d441b791b7e8da706d701c700e345bc2127ca6ac449fa1929097c2b9114aa0a78c57e0a90c56d50764039301d990ec28760475f21d9516ee0c770318011a408ac093f4324a192916ac062147c721b050d8486c44b0d219880cc80cce064b032980d4a06c80336035bc2eb80596031a81140177c8f9643e0a1728194e0fff03e621f290f9c87fe07cfa1ff00fa48ff603ea21fe01f5c87d947dba1f790fc487e643f521fb50fe08fe655d381f21175c0652438e238fd1b4e06d9037501ba409688486284905e243faa1fd81fde8fe703fd01fc40f9287ee061303f5817ac8fcf07e7016301f8e0fc603e323ef80f8a859c02c707c485db0175456f0076545bb81885080085e14360a1b090d8686620332019981a7e0d8e034401a882e4e974545e302f7c17bc04f94d060b2794f18a430127e864a55b5215400aa207ad43d0a9cf516ac0dfe54852369c831c9c2056cc07894c12878a95b20a4fc3d2c2d5855c410d5482f036fd34b60dae03cca371d2ffc1001127c85e14324a5244298e14560256aaca856282b2e464b0abb0177c84c20d7e219980cca0674034401a881aae0d5e0358035d80d940d9604fb213e936288bfe02750273c09d2081e441f01350209e079d43b2a1ce40eaa0f5703d222a3d488c8a190baa0bbe42d62b0282b5217850c92ab240d792325956b410010bc28bc60ec7a19880cc206a502cb0abfd0ad48bb6157608a190ac62af7030b06208200224f90bc285bc158102ef909801d9012bb86bf113ec84fa424b21998083a0665033a035d8e3b42ed855d8161a0c431afc4333079a10d1009f6427d220dc09d4207a0bc286c14361a6d010cc40666030b01b440d10065d42ff04fa82b5219250ca8269b098806218270042382430a5e8a8e871d8200a404449fc1b9955bc8da7045324d08200a1b991b9e8da706d701b780dac2acc11bf056302ea86cd80bd49b5e0a2486b9847f9809827d2135409a84ffa08c6105a0f3289a704d313fe8200a1789082a04ce026801ca40e8a0ee7155b214f055700ed74a648aab00eba8a8f1dbd2aa8424aaaae82b52aaa81dbc8a7f15542125455580ed742d607970f4041348a26c119846f41494554a075d42df0eee822a0a16824a8aa61123caa823b1484e93b23093f4242073311b4e06e6025a215682e6014b65528855a024006054296caa44090806302eff093e449fa15a90c948632063b818e00ee0853e09e32369c0dcc071c025a21949097c0ca60256a8a1919ec8cf742b0019900ccc0676034b01a44e90424f90ad484a0025a8a3fd0a780541053f814f9533c17890c948e1e038e02f590c62194a127e864a54f62764054b68b8e02e403b3d1e7c863002420a04c5b3ca9650e8aa542127eaa53425803a5d0e9a98250e832a4d1527aa7f1549c3cda0ec08630549707aa14fe0764849fa192954848a9f02a883b191e6c84840b980a5e94fe01c980ec08761550c2243808008401449fa31dc54488da7038c01919191c8575057704bb54d521612038f212d12fd08dae027281b5809f2841644d30109150dc100108028da61252a105909ca0424027ca26980c42881e4cae86c1849fa192918ee278e46d381b980e18071c039089295096892ed027281598124e0646427ca1c6509a206d5037e814c1156c065242ec032f9437c85a40b7529ed13840a43052f6079942420a7d11b4e732e0c948da6038e0a4bd3f9a8ab60b5196f694be294e94bc8a78c52a029d903b0a1e840e6207994318293e8200a24fd08e80475023b03a5d0e82874842ac818c1494c24fd0c94a95014e8a2a7c0aa0055113a20ec68200a24fd0bc4a9c442be039bc0f38876443180121052508709538e070a94c001c981d7c876043180156418eea6f2184ea48e5240291a0200a24fd0bc4a99d46d381bf00e3006464647215d40cc012ed5276058482eb8071e425a25fa11b5c0602036b02f59137e05f202982285d121c050244f304168200a24fd1b4c06e6070f01c70494a84b4497681598124e2988032321c650daa06fd029822438082c885e05d7a1be8200a1789137e09be05eb21059092409e74375297b54be018c00c5aa52a0c60397e18ee0491529f0401449fa17890c948b8e02e401cf80eb40ef707b703b3d1e7c87a643c8218c00ab2048405b3a1c250e148e1746d381b540db20da606ff038780e3206fe0298226fc137c0bd6420b231d8123e09e7505d0a9f02a8015444e8a3b1a4e541d762dec12760c60062d0e6321e70127e8c7702488a5000968856609e32369c0df405233e5724ec3ca918250f3d093f43c521e650ab204841497a369c0dc406fc052f214911bec8dae06e78730c25a424fd0dcc06fa025a21490123c181514bd040142f122bf80f3884840b69064a4976858e43294379d0dea8da706d781c601c7c5bc20dec8dee46d381b54dec437b90daa0dbe3991089f12ed0da743b107b943caa1ec816ac04663713093f42592704849fa19290aa207aa079b21e850c600c77024881210283424de2922148102d6015a90c929afc4333019940d080688035101ac01aec0d8f06cb027d909f49c350310a1b050d8486c4433101990199c067a034c8365c28ea0cfe034e0a318177ca8db464b02abceb4c15a90bc286494328219640cb80ae642aa0a3410c7c8bdf18af28cd4ecc894bc5bfc17850bd4987905ff013a4164e231d16ff093e45db012e8173c05ce46870400545e05e18200217855170899604cb8764027cc1160f08c9eec5164853c054b09ef051609fa650a005c05153056a4324a19300c9c076242a0a80b83088cae94412a28d0b880ef607af01ed94224a281152e07ae5011093f42b5219294fd28a7f029f0a245171e05c8079f21e9918ee049102dc2a21038641005511c841550e9093f43252a1350aa00551079b21e854e7a849106ff2369c0dc4520e4f782878143d8a1350ad48ee6143a875d82b522a5c50ea3b1a0ad487ae0767a15053f4c24fd0ad4864a543321710171e05c803d709fa50a7c07a6463b81244502e16e20ad4a85e477303b9c1dec27e9453f814f9385424fd0ad4864a542222a5c0aa0055107af09fa50a7c07a1424889cf5273237fa1d3e07590f93a7e982b52a1110f5007b613f4a150414fe053e1384076493fdaa0cd214686b546b7235bd0cc40666066701ae40d1006a20362018810f7485955409059482b52a0204fd28a7f029f282c8323215d453bc18850d8686c44aec21998199c05ca0351035bc177e85d41383216550b288aff02c48a058398c8c770248816e927321c320c60048402daa60e4385410010bc290dd45fb810b00bd485f009f3171a434d21988d7dc3d595000171a434d234dd0cc406660330a68e82b5229fc0a7c1ddb0f35237a219f056a53de09fc10ec485410b8d21a691a6e8662033301985337415a94fd28541053f81c980ec086304fcd149102f029f005dfc52080ad485e045dfa17284f808a7f029f01d810ec28765463b81885127c86c14361a19880ccc067a0a5ba1a88095a9f7302caa12f80ecc8aff13e2a1568090c045502daa786425ec24fd0968a4ec13c007b002dac19253d6c2286536f94b78a4890a3849f215a9094004a30252012d44dcc853c02a0829fc0a7c1f2702e009cc84eb4076143b021d741d8c0764076781c980802893f42f1231dc0c60278013c72369c0dcc06ec06ef81c30494aa765425a2207c0acc092705d7816e9098c8605023404f4849fa1bf00e3006464647215d415dc24ec0b09014c1096884d10bf42139427cc1005127e890e13b2a369c0e3006464647215d415dc12ed5276058480e3a871e425a21b541b5c09270bf421bb40dac0416442f013190ba81482177f0401449fa36980dcc06ec1252a105909688926042f01598a32c24fd0c94a74b45c702e3c0b9007a6479f231dc092205b84318012100e189d2116cf093f432529ced153e055002a881e851e6c86300242029790df88da706ff031dc092229da4e04948202f0a1781173c06214b0629c61178c9be61a1c86884331019981b2e0d6e03618866031041005127e85e24267013400e520ee703b823b790c600484052fa1bf10dfa8da7036a81b981b8c9a464dd68616031021b090d8695d84332019980b9c05cc069f01a200d4427004e0d07704c128ede83d1a60943ce43dd81eae9c0a0e6298251cbf079d4c1287a48200217850b2a859442c322ff8107c13e6080085e14310a1b050d8686620333034fc0d1006a202caa16510be0161e162f05e14f45017a90c4093c10d7306494a4881781177e8b9e0f67a8a190cc40cb621a105e14324a2f3c0bd00622031181890193c0c9f073f83ad81d6e077c03d801ee01efe0bc702f30325c0c9a2648534a09ae916ec26c05360817084cc61da24d7c15aa0ad4a6bd42a0a6bb9356a9a1c0b841da24d5026b6429e09ac8b9d415a94d4426aa03b429ab5096a26634234816f9297c24f928ac12b60d824142092a993618ee93b2127c84a0134e015a94d3c269f42a0899303b4417442dac9a1d326c14f04d0e5cea4d2e99620ad4855e056b072e4310c1254152c264c4c9b10d44d2504b54a5f1d1a1eef04b44247093793448768834401a8813ec84fa4e8f04008b9d0170cd3ac1001127c856a52ae099990cc4066106bf099b90ccc0698069b835b80d860ae645dfa188109800618424c219e5199c068904fb266d427d410010cf00688024ca126113ec84fa420e9818849f233b80d6a522a08009afc4333019940cf00688024ca126109f48478303104694c9d1c890ed1093f425a8173809688bbe448f02b3c08c805d4098d04b549371acd0ed1056a453f814f8304c3cfe1e1ea5f103b42152532147855351a5d764c1c985e0dc4920502f121b890dc886e54b9ca369c1b5e06d9038e037981c6e12ed04ff213f93d4c323e0ad490d5527c897240dbc96630fca827f909fc8da703c8a1e6109ca0da6116503d39157c2619079fa2a9c0a7a0ae649d285358200a4e902f141708f0ac1001109e2c5e0800841a0b0d04b4424ea1279091a4f562eba8c1f060f038790e20871246d3836b80db206de037101bb80de00dcf036c25fd8dc004018f4584008200a24fd0b841fe9024f212752322974a421081234085c169509c9056a52c5a14f014fc054007a723cfd391225d0425f031dd2f2c2b38329497804588063002e00c8e92e685e2849fa5d751c3c8e1f43882369c0daa0dae036f01c000e30072206e781c78096892ed4ad5093e52da89720f58493e44b9209fe4f4c84fe8e9b86f2849fa1929096a063012d0052210de086f250daa369c1b5c0639037301c700e040652425a24bb4156c53462eba8e1e470fa1c410e228da7036a836b81b5e071806ff8373c0e3c0df70976824f93d60893f425a812d10b8092ea127e864a46d321b590db08da706d701b640e00071806e781c780e2404b4497685d740acc064542bc218e4156c194a4ab0962211aea18442e91c89049f295d14aec0f7752bc2130009100bbf435aa35b90cc40666069f81a88162e165209309cea0cf10f77486a2559849f212b50cf48cf64331019900d6a06c106b3892dc5dfc24fd0c9485c0063b819190c5a065245d702b380af08cbe425e011c10b4611b6127c84c204bf9cbb89a08400849f21280096a04691297a16f84a9e07be42e71d3082a5254182f1293e42eba1019436f236fd1b4e0dae038e01bc80e3412ed0f4204fe82e005e3c49f494f613bc28da0ad4a01d0bcb85f7c455217e5079fa3d390f30847902aa014a5157c14391a4f249b430303ddc127e8eee03d903dd80e72075507ab81dd8493a24fc03dca17384a0e0784525885d75183c078e470f2387d0e20871246d381b541b5c06d9036f01c201c5e0dcf038301b6009688b2e023282ebc4a0a11b60ad4854149690401430e02298082c96c042c682b3c0ad20c37169d24f603c225d751c3c8da7036f10d582b521504440614ba0a64817002922078e422b02d59269417890c94861c0373237391b9e86e946d381b541b5c06d9071381c601bfe0df6071f84bb40c8c863005f3018b40a460610432921808159c14ea499e8da7036f0470849fa36980dcc06fa06ff038780e3804b449768119411bc8dbf46d701c68497407a451cd090980c40861547510bae0ca50546494f056a42a084f890c906208238241a12544880c2974149149491050422681b052a5879a208028470446fa229808c2105a114e105a0acc092735a722c2127f05ce11d082ef9463a05d64d79290a86b3415a90a86910e48dc853c02ba024fd0ad48f77077701ec81eec073903aa83d5c0eec054a02a4015180f08879d43d22880c08f205540a5d05244472007b9486aa1b791b4e06e6025a22ebc08ca21be44878125919dc86794331033380d7206890a18962d82a5076982a50f0e82b528dfd14fc0f7748c9040142f1227f909fc89b704db13a282e0090e40f640f5707bb03bb80e72075502b521e112a3217df0bcb880742fca079d43caa1550157c0ae6434d21a710d3a86620667019a01acc06c4035c030fd185e21920a6b0bbe85bf090ed0d6aa2e10331053582c1815100c430b7e117622d383bb08928440614ba0a4888e881ddc07b207bb01ce40eaa0f570a8c85f7c484c90a60cc4763e0f80a40403e68f978200210050bc285e242c4816300b1a0bd6420b22f5c105c081e49ff01228481c143102f528e680c408c2e0ec7a19880cd2066d3bb906b946bb219880ccc0cee034d01b181b3e06cd10c7849691fea173847428bbe4a18a1ae50cc48dfa0800840143dca2d581f1ca3ac4a18a30580c1006b9435d235d91aee8662033201998199c0cee0687034980d34069e03630367c0cdc06a0036681a480d580585058b0863c16ae07c5424b21228103c845e041708e80082ca1e5023181e750f84863007cf21f290fa08ffe07d321ff40faa8ff707d7a1fe40fb48fee03ee21fd01f7e87f203f223f7c0fd087ec07eba1fa41fbc07e507c7a1f840fc007dd03e223ed80b6207d803e1a1f581f4e1f4647340620430a85928127e86e60707812d1175e04650b4d0b7e45a9239a0c43056a4314a3159155e04d410b98ae6820021b0d0ccc0688027d25b9d09d204e80da02135840f415a90bc2864942e702ef946fc8662035c8613128620c9602b005324277c9b36027485ea8318052e82e02379836081885187e94314956219287bb03d5d1bb43d5d1b5415a90c92a2cc43268325845e0077611b6215051b541b44fd648d91292207a443c223bb80f64073903aaa3628a3f08d551af431dc2a3216a20b4a22ca83d221e111ddc07b2039c81d542f9c17970befa2a9849f2880c2974231d05df2172812de04ba02e708d190cc48d22114e090e0847073903aaa340835c850c40c429e0a42af072e4f05410050ad48cee069301a680d8206c60efb8125915cc86204a18a30580d748d7646bba19900ccc0cce033b01b340d24048c50cf0109043ae22530a8c87b00082c879d43dca18c0121c0b0e0b6b0400449f215a90c92865c065b08c0d0cc40cee0341034380d3406c105732188112dc055402ab050c5182c0496435d286890cc80402033b048c8200224f90ad48675035c850c40c4086c3436221998199c0678034401a7009f48ae644b70125910ac12320ad48b7e02a181dd8127c856a4324a8b84177e85e04e7ba1970097410c54a1b8ae68324a1ad51adc8d6f433101998199c06b906cb01b10218a0c7e432c06208306201f82b52192516fc054302f028651173c51760c7a0f774581040142f1227f909fc84f1027814fa838c27e6471b41b981bfc60660802856a42f125f7c456084ca04cf013400e52074503b8231dc44920ede42a008715149c8a5d0f6415190bcb81ce40eaa07a442f1231dc2fb622a106472317817ac84f109fd093f438c2369c0dcc06fa06ff012d1124e0a765009852382b521dd8452685410f09224511298875c0eaa07844a48854642fbe1ec01144231dc3d241e910e7289fa0c92865046cba1b350cc406660360835d8a33c5f6c0f3a8401449fa17890c948630064721c610e328da7036a81b980dd80ddf06ff03898096889270bf42897042b4843003028105917ac84f445878243809c205b545f721958435c87f60ba80bbe45cf053590cc406c110d681885182c72fa080285e244cf013400e520745076f21dc118ee8926292251fa2fb60630029d25df8647410050ad485e24292811e40aa82215111aa267809a0072903a281dc118ee17db10a3053a849fa1e910f0887b2039c81d5418ee21f84bef85f6c173c149105df217504414093f42f123239191e8c5e057704bb517ac96cf0b0901c75096886d5049385fa10e1a06050b7506494a3f21ad50d6c8662033201a401b2e0d27029105c4432841c611b4e06e6037d037f8096885232b5b06654667a19980cd006bc0a189afc864721c611b4e071c09769e0d82b5219250ca08d974366a19880ccc0d0e069301a680d8c0665034882b992974052210b9a14a509aa18a60ad4847902aa014a5092c8a6615cd0c770baea38790c600da70bae219800e30191a0802893f42f1215f415fc0e6f075381e710f468630063b832390e308da7037301c30096889270b73040142f121338133c07704b7b84fd83510595849fa1b980dd804c60969093f4373037f80968856614ef06f046f32369c1b5e071c071b04bb4322c146826341785187e85f80c43184d0d8306f04378a369c0daa06fa037e8149101241001103c84d9042b09ef82b5219250ca0862902b001488294c19250bc08bbf45cf149d85bf04314e7bc1925196c175a430c15aa127c856a4324a25bc12dc17fd05df22b990cb85c8214fc05400f330400424c2126508507ad20800893e42b52192515ac0654032822e7d0baa215744bf085a424b416a846b427bd2970293e0ad48489055f8125915cc8526047b04ff829a48595149c08f60cd809ef8200223f90ab08402020e85b41117c8511187f05260a69093e42ee94d78647216e92d141c620800856a4324a2b99098686540244012240ca0881e431b05e9c0cba89ef4a3104ed837827fe0324437f91bfe8da7036a81c600e3a4e6a0ef2817a41ae20fe108ca1ad50d6c8d6e46b7a19880cc806660667019841a7e06b90673819e00d440671046b2235d423c212843b898068200224f90ad484ad5036825f83976892e42a0020d847f41001127c84a3107a21020fac41001127c8bbf42f028445094620f442042059849f219254212877104a701938300c984b0d75093e4256a130411ac8cde466fa19c10cc406640333019d5072c19e919ec86620332033780d6a06c106b38235940642efe127c84a0107202efd0bc084b9046ba337919be86704331019900ccc0675033d034fd049c24f90ad486b546b7235bd0cc406660667019d40cf00671046ba12d8c0041001127c856a42f0a8265132c0997026601dc4080a04081055a1ad50d6c8d6e46b7a19880cc806660667019d40cf40d3f033601a380cf006a203388235911aea0b64250011e8c00424f90ad484ad4260825f839768b1702b702c990b00050608a3093e4324a2efd28fc14ce43310337811ac84c10256a33d934ba8664065b019700cdc0d1f05138460849f2192540b2894e032704e04c034339c1a7c06780351207b82a5178f8c0321ae50d748d764fdca19880cc806660673033b80d3c06a1035a819d80d400cf703668178140c20400449f215a940da84a002e7025bc29b2892e453f012310804085702c30b268200224f90ad484ad426001261125c8540047f21008083c0b17164d093e4324a51f8a4fc1ed00f7490a34a129806860781001127c86494a75260190d7286ba46bb21af10cc406640333019a019bc06b1035a81b041ace0d7f067b8333c11aea036425001304116c045c05dfa2ef9103c8b770be682e7d187e8c960c31093e4256a12e4177c9f52187f07620767145a83c221e08c03430580c10060d07bb81ce00eec07543c3f0b973ed1046639910559026d052e824c25364098012b60ad48a3f3d9b040142f12804c3ff892ed433001c712cda0da703781fbd8200a17890e309fd11c6d046608dd1ff6097687f8c3fda05e2437101c603fd2864846e7a1ba518be062e06d701b640e2068b60dac93f63fc706484f589ff9836c04168fed05e286d381c70976c1c710e3c8e3f46d3836b80db206e2036b01ba4ff4c369c0dcc0e1e0fdd81005127e849d424f21208090052be0bc48da6436c2369c0db20718038907bcc32447f5c79f4323d0c90863a34a7040142f127f303f9a86e243722369c1b5e0e1e06f31fbd8c06040182f1236990db08da7036c81b880de0071803890127913fc84dd029602f590c74323a13fc93a409fd06e5436c9ef5835ca35d90cc40666035a833dcaf2c3a5d2dcc86e24372a369c0db20e1e3deb05e142fc14eb82f0a17b8283410010bc2899602660506825b04998200224f90bc2840c0206811c811cc05ea4497a56a835cc369c1b5e0da606f31488836f236fd1b4e0dae06d3038780de45f962cc643560d728d764331019980d6a168543669ea5862706558903175d8b6c9680832521bc10de48da706d701c700e0412ed34a51f730310a1b050d8895d84331033380b9c7a6e0c928c960af586218c2586cc82e0872682e08ec68360a1b110cc40cce06b794ce82f0a19253d5e0bbf4fb114ce82e18765833101a840d82059542ca218810b060bf7065b1cbe82e107658200224f9111e04b6040f210a0497424f90c928cb6026085d68200224f90c929f3b464b02e780c4286c24361a58310cc8066602600339c0cf006a2049721655083c23fa0800893e4310a1b050d8686620333019d4296e867803510128012de059444972215c246419291bfc071c0a028a768200a24fd104e0414023a011d408ec08ee0258012c40820148202f0217280b80056a4f82215000a820e97474727c312eba8e1e46d381c240c602d9e3e0c06300f82a297925da967c0df90aee0318170483a0a7ba8126e86e246e321b951b4e06d5036c838781bbc06fd0f7887b441d2e85e24b9ca18b818be68b60ad4975d07472421014fe0e9743180a5f849ba1b891b8c86e546d381b540db20e1e037e87b690ad4975d0747229fc1d2e85593d0305e24f6883a5d0ab20a5e4296a26fc17ac862e2fa3056a429e9ec186cb9d0085fb85948a489cf78677219e10cc4066606b714ce82b5219251b2e154442b10650826d052d8d35074d8384a1c291b4e06d5038e01c6425da0c8f432423178f46c1925192c74be106c207a127c94992939062e2cdb1a5d095b06b546b7235bd0cc40666066701ae40d4406c421a305f62da3064942f0252785dfc1b050d8895d8433103338172e05cc06b794ca86d386fc826e813c45eb418850800893e4360a1b150cc406680330819e8a3d442082ca417892fbe5a12087053720bc2864942f5272f90d728cb62b5106484647a1810b26418c052f41dd40ef09e64077721885080085e14360a1b0d0cc40666033081ae40d1006a20e8d013e93b3205ea427502ff8103c8582209f180d103d173d0c4306214b960b3682e904bd83068eee8200224f92ce01731446ba5f34112c509e165e05c10f00a18180c1a060c060b01820f25c1b991b9e86e946d3836b80db207180388038fcf0dc790d0802893f4413811d008ea0a960d1b09378f1307900152c5f0a127c856a42f0a19251dcc0775077b017a90d728d764331019980d340d5f035881ad419ee06cd05bf81781177e9e1705cfa12b50ca804c215cd05e14f0aa3b980eea0ef602f5252e4a2d417850f6210874a5c85ea82f122a58d1d4375d1b5c385a2d0a8b9e3bfb0a9634eb0bff0301051d82b48652855b812040ba212f6175e12d20c94871c039096b3849f215a90d88961a466701a701ade1df015cd0da72e251de54ef6077ed21a8746a0c929df70ca10eee03aa877b4152c6a56127c856a4324a32dc196c0ae64b0e212e85df41e750908127a2c76371e1d4c0775054b06a551b8e8dae06df95ee8200217853b561ddd42bd02bd80f629ceb209f1dda0c4308bf085b18250f4106c14361a19880ccc0661034401a8813ec84fa4200277083b381b4047770135409ac079d440f22a3c139c04e803d2256cc16ac6e26080085e145f782ff809d404e9040f21350107c104f077701e910f3a845602a281210093c86e246e32369c0daa0e1e06f71d688200217851d4c07554ece2763d0cc406610ecf21b0d0ccc068803511d4682f0a7648310474f93b321886397e19ea0d8286c34331019980cc2068803511d4182fe013e939d41a220bc28d0e0360813e90bf818820ad48649464b019300c4286c1436121b0d0cc406640333019840cf40685034801a641aac06b903640365c19ce0cfe034181ab80d1006a203580365828b409f6427d26c5115ac7166387c2b9a080085e142f121b050d8686620333019840d1006a204fb213e909a20bfe02750207909a8083e082781e750ab20bd64613050e8200217850d8286c34331019980cc2067a034401a88210e96ec427d22ff809d41d1b209f16ec4e9e84fa855b84b48da0062182002178509ac05f00a23881e8e8f9a9586d7036fc86ac24fd08c80568025a22adc2bc45760310c24f90ad48649432a018850d88960c466701a701ade1ace15cd1454127d160c0c4305d60bbd0da70e13052130471bd621ab059542ca210b0107c207a314c10020cc806c20c43093e4324a1781177e9d0c4251819302e348b9f469b21990359424f90ad486494869219881b2e1d00464b0195029ac862142611310849f215a90c9286504a5ba32d80cb804ba0988062088698365c0c9285e045dfa739039ce1942080085e142bd02bd80b2486a243331afc8a2b145a841f0595865386bf1284631fe0c928cb6032c81881287431fa0b3c8b3f167d040142f121b791b7c8da7036a836981bce0e1e06f7010590a040bd6445781380184c14321b4e06e2093d06e2352b0b9f433106b185ab0115846f415a914fe053e0f33091e126f0ddf037c013d428ec19886874178528bc19260ccc35da09309801177f0400449f217850d8286c24361a1b110cc406640333033380cc20675033d01a141a2c0690034c81ae40d900d970673833f80d060d27069f036380cf00688035101ac01b2c0d6f04fb213e921460996026886f4c380c1c730ddd870f9390887684e4421308177e85be1eef093e4256a5d3012de6f560800893e42f0a19250ca094d645cf02e5c0984097f05dfa7161092c841d047f2207909aa51a2127c84950e10a2dd838681c59474f01d60094a170a0da02269c09aa0e8f474b22a3c0ab204840318014c10df886fd46d381b540e38070126331c3e4200215a90bc286494328251d429ac8b9e065382e5c0ac20abf029106b6c38888bc602f8013b508580b2736c705e142f5261e417fc05fe05939b1e8200224f9177c84c20256a5d30103c841d041b89768e12040082f0a19250c4406230312039fc1d6c0eb703be01ec00f700f7f05e381798192e173a359b08d7446b220dccd8424f90bc2864945dfa17810984170a0e05a18880c460624073f83ad81d6e077c03d801ee01efe0bc7064b85ce80b866b360bc294d64da0217c00b2a1d520800893e42f0a192508140e4f073301cd80e780e7e020182038094404a6032825c28194c05ea45eb8269c0be004d505ef8395d2e4e8e5e45cb8156411fc1bd50392a1210151e1be302ca873882f122dd80c6005304bae01bf10dfa8bd646d381b540c74071c038c96f08b970dc7824b2299c246415a90c92864d064b019680cb8056302b101580177c8bbf45bb06e8837761bc24392a16f839c417850a001bb202f522ff809d41b7a376d0400449f211c811cc04960e81093e4256a6db112de605e0800893e42f0a2f180be00bdf0276a18f8101e042c042b012b5209e05cc04b7812585bfc1001127c85e1424a86e500bd484ed42f802f7c101c080f02160413c0c7c6d960bc28bc605ff013a836fa87230727839980e78073042a29a4f8200a417811be86de46dfa369c1b5c06e606e3812752796091f082d05000dbd01d50db641001127c8b7702de82c9d0c52083e040f2161908e408e702cc04e9c0a5213660800893e440f212b509a805cc062b9b1e8256a17305bfc6bed2e4e856445cb86bf4d6ac1001127c856a42f0a2658292205ea45df21ae50d748d76435e217380cc406640333019a01a1c0d2e034d01a0419ee0ccf027d22b99095a97a7040f210a410ac130e080085e14360a1b0d0cc40666035c81a200bd4899613ed093e42b5217850c4286c1436121b0d0d888662033201998199c06a5069781aa40d10069c02cb027d915cc85f0026a82cd9097015620c7c2dfe0b582e7e127e89374371237191b4e06d5037303758a21410010ad485e14324a17a909ac05f0026a82f7c0c42881e4362213a008580cce082781a7015cc865405578576108fa172d0b098b7f836186218324a1ae41b2e17ec0ca111dc21a506621b2f05cd0310a5cb0b8f417850c9294910851843780bd486214bf601b050d8486c34331019900ccc06a506cb81aa40d1005960328227d90b9a05f00b33040046738349ccb6410011a1e06c23383093e4cd41ace863b829d90c8c86300a47060217ad04c2177f1a450be121818351a175d0787a16b0127e856a4d4aa1b891b4e06e6037601c7021a48662033a819e80d2a0d7e0d558422d096a04b4448f069ec175e1a4f026323d3908d01823455f0798849f224fd0ad484be0250012d109021a9c07a722afc352e9a760260018602c3418820c949a4f4c1022b38b29c1594d27c15a9157e14da0802893f424f2127509060481048f01240808c1005127e8e1e438821c491b4e0dae036c81b881b9e06d8024f21275123c04900d2f04b482468233826341578159e056603cc23d3909cc14d60802893f42f125f38346c049e424ea120c0902041642469a4482f121b890dca8da7036c838780e380e3709768323d28140c7617ad08ff082d067a49bf8cf6849fa1b791b7e8da706d701b981b8e148b09690c5f17ad057842ae065284779a468248831dc304a049d43712369c0df40dfe02918a7682948f3f8c041a2c825a21b991b9e86e946d3836b80db207180388038fc25da0648462f018b4d16c17890dc486e54b9ca369c0db20c5e0316838782fa22f5a333899f642e70687c3166908b433d233d90cc40664068701b041afe667e0ad484be0cfc22b580ac20abf07a72683520a086c14361219880cc80d160347014002e6618251e7f10d33417042c162f04004342835f80c300620436121b0d0cc80666067381a0c1a4e06880351013e909da840202160604c7bbc639c329e1e46127c856a4cda2128033c819ec435c266a00cd0069d15cd093e42b522ef909840ae6434d219880d2a66ee0800856a455302b5831ce19d04331034381a5c06b504fb213e90ab099bb4bd3814940d2c86640c180198c40f410010cc2069506bf066ed0d6c8d6e46b7a19900ccc0cce069781a200d88055844fb213e90c4084d4030c2273840f424f9177c84c0029b03d39304a63e6139c606a316699a805df266bc2eb410a440f435990d6886620667034380d8206c0333f06b546b7235bd0cc406660667035f80d1006c4027d218810a2418620ad48f0f4cb4862cd0abc0ad60cbb066040f229849049fa65700968864a423286609091a049d437125d4d1b4e062d037601c700ca485d9098d18862b1110504360a1b090cc40664033d01a940d52108b42cb0113459bc1001172c05ce0845a60780cf48f3f4331033981a4c05284294a107423f415a9097c196003c8a639d0ac20abf03cc25e8c7a7424fd3092195c096906620cc305e24240812790dc486e54ba9a369c0db20c5e03168387817ac975d2fa30401449fa17890b9419350787a5e3c309204b4455b812042c10849e445701b890dc89753420b2369c1b5e0c5e070f0379817ac975d027904fe8200215a9323a0ae6434d234dd0d3886620333033380cc20d7e034401b1013ec84fa431021861139c081e426a03cfd0ab2048430870aa60869819841afc04004c85a19901a1e06c204fb213e90c40861844e702079308684d402420f3f8693834bc0ab09843420021005127e88ef0241812040a5484b44bd38373d103c8dae021201b5820b424f90c9484c0029b03d3909220c77024ea1b892dec8da7031681be81bfc071c03292148c159c29da0ad490504360a1b090d8686c44331019900ccc0cce033081a540d4a06a9034401a701ade0596057322a98154e0f3f4c6121728303c0630024203c3d13ec84d10282014c1166c86fe457f81b641c2e16d60800893e459ba2ef92e2a050402600207913ec0536021203c3d1e9c972b48c8975d82b52629c0f2290504360a1b110cc40cce033d01a702116855615cd0503314b04362dd1093e42b52621431100bbe435aa1ad91adc86b84331019900ccc0668033d01a940d0606a9034401a74211685960573212e00aa8059a479fa61e413ec181e1e1f05ce0a2b108b88a1975d8c3d03c3d3096056a467b0422d30f60ae642aa0607879fc613434d46134c3bc1001107c13660800893e42b521a081a1c0d2e034d01aa00d8209f6427d22b990c4098600845a173809700554026ca20f80b3485964c2586a68200233d919ee867c433201998199c0d7f03328353c0c30859604e702079107c08370bd3a17382cd41990331c19881acc175a0cc80d670bad0dcf46d701c402eba597a08008419135f093f424f21b891b8c8da7036a81b981bac04b4422a04bd836a8371824f415a91a1e86884332019981a5e0d372ed104e504e7013a00f308f4e4248831dc0aca0a774b0897d487a7212100c6060820a6a8536427409178248831dcbbfc12100c601753093d055415cd17a7103d17e809690856103d048c092d0431082d06fd4a4d09378c06a10d809b285944294a2ddc23f4507820041279093a848202480416830317c283648c678b3905e18329218b4323424bd0bc0941f0cf1092e424ca29f8246411e808f2315a08f2293e0c7032fa0ad48a7e0200224f90ad485e144cb813340ee207790256a2afc091214d22e349431268917970bef97e5863b81598124e29de080285e244ff213f913be09de29f50e1e4b36a369c0cc05aa2127e85750567015982d3a12d20dcc12d2172c519a0df40dfe0291853a8325238dc1c7e5a0e2f98178a0892235e1b4c86d84b80a4e811b4e06d9065f831bc0e3007122c9b05e24bd9a24782eca849d462f018b40dc486e54b368369c0db20bd6438e038dcb45c24fd0bc49765462f018b42d9e166d025a22f590902063a0a02049e84d3013502ac414f4154e2b9a09220c7702b2813b814ee8dfe46ffa369c0daa06f0070f85d74b6c41bc11bcc96d646d3836bc18bc071c071b139882f1236990dac86d846d3836b80db20718038f01c4825da175d0647a5c050c908c6f2c9916f6126f16090e310bdf149f05e142f1219290c4a0c5e0316819490e38871e46d3836b80de007100bae82f5917de05ea42c0817c509a227fa0ab02b9a2dec127a1b9e12d22e72110a2e8105e2437801c6013fc8c8e44db9684882185e28325238790e208da706d701c600e3c12ed0ba0865282f121b892e728da7060f83078a7c4369820b413a0139c1592080285e24826a27f9103e464a0ad4856e053f83158b93c18e0323410052a32173927ad172c166f10c92a4f14db0ad50a960ed106e24372a369c0db2071c071b939882b521348b6bc52c846b4127929341bf61b5c36fe16ae2d7e285e1b0a080295190b8fa120820b419250d8286c24331019901b2e06d0032a8650824896f88200217850af40af70b33093e42b5219250a98054d15cd040042cca107059bc1c70329415a90c5005550a530400449f2110008862cde09d209cf0ac9056a42aa8a4f82ad0149052f42d9d0c9094f70e15064a46d321b591b4e0dae038c01c780ca492ed2d4913d309390c772d2906e24372a369c0db2071c071b84bb4323424f9089a04b62575040044fb213e1109c0876103d14ba13ed0401449fa11d008ea049c0e8305e2437121b911b4e0daf070f0379817ac89df09fd04ee09fd0aa70a0d05e2437825a511b4e063a29f1060417ad044c141d05e243732373d0dd28da706d701b640e300710071f968c82f0a17a90c1c86b9433106be849fa38791c3e871046d381b541b5c06de03768373c2d1a04b4449304c6865f06528200a24fd1b4c06e6020b212d1114c0485050b248a0211c18b40e30192213fc9493142d062d0c9106380ca50e1e4b36a369c0cc00718191f064a437321ba51b4e06d9038c038fc2ca619122d1a12d20de0963f1bcd100d46dfa59211b5c09df2919045408db0bd64976964b86d3870c8613026dc13fc9493142f06c1187f063a17ad06524976831bc647c178917ac958e4b278e1e86d3871c849fa19290aa0055203c0a56b113bc04fe4a6d0a3683050303c2f5450c527f052ca2c121bc20c948e1e43882369c1b5c0718038f04bb40ca48638191f0dbf4b24256551b5c04f2291905e243732373d2bee8da706d701bc00e2009fe427f226dc86fc18b432941158236c1b992bee8da704ef11738324231785eb418e8647c369c0dbc57ea0bc486de46dfa369c1b5c0e1e0379058745eb415a03294369c1b5e071c071b139a86d7036fcafd41740657417890c92861c03caa14082c040a164286a19410bea0ca60c2905e1429e02a580a94054602a401d950f0887a443cea52e809f489f64274813542f5410b027cc26dc4ff41ac40d6a58520d8486c44332033380d640d6f05cf8bbe8637063e86ff237fd1b4e06d5038001c7498cc1b052bb0866229ad0da71bfd0a96024081279097a8dc6436a8dd682b5230bc0ac41452127e8456022a01ef40f5a12d20f728f7607ab90d58200a1b991b9e8da706d701bc00dac54060bc295890c4307a903da843547b3419250d8295d84331017341b2e194228b42efe196c2efe0ad48649428f015c8177e8cb6030c219411afe86640d99142f0b3306c1436221988199c067a06b7851682f045730177e85e042e701734ae2417850d6a8d6f4331033380d7206c40adc05ea849f217850c9294b7433101b042b7005ea46bb2199819ee06cd2967060a0c3d05ce296f05cd02f02508430f411983cac1828310c15a90ae4145a4ad4862084938a768ad301700ac44198867744f0433d44e985dfc115025a424fd0c948b8f02e485490080285e244ff213f9243a89b6030181814082c86d4436a81c205a7410050dbc8dbf46d3836b81b4c06f22a0305e2490e82f5913fc91711c3d05ec0cab040142b5217892a52041646d321b510dac8da7036a836b80dbc06e2037801c600e10070604ff213f92a4e04d1090ea136809ca04f103020180c0c0a13a0464722a5c1ccc0e9e03b901ea41ebc07b0079323cd90f428625028f02af80a7a046d446fa223808ac0b4f03d6a2cb82a540f574aa4a132015be145a4763219e9093c866204778349852b454b50b9a15370aa221988a9ec19251a2c0d1e06cb827fc0ca08c2f144f06a8035a81b04166c8bbf458f06218324a16590d4a8d4f4331033380d8206ce061fa30bc328450b85df416590cc41a960ba82d3a136c152413fd09fe427f2277c90ec10050de086f246d3836b81b4c0dbf2a0706d50e1b0b374a1786b6820b236990dac86d846d3836b80db20718038f01c48a864431516fc06b949d305e082f121929274092ed031d018e00c908bd643160652820b22298236c518c20b4369c1b5c06f0036b01c4013fc8416426f0bd6870f0bd6836a871986b7a33380d8830fe127c864942e681738a5f4277820b415a90adc0ad614dd05f90cbb040042f0a303c0c1405ea435ca1af10cc40668066f0333c08d488d644178219c40f42ab8283445c437c424f90bc0896f0933093e4324a19e81b2e1464095b05660af113c4093b10d4296505bc0a3f01781172e14b7177f056a42a08434ca3ac431820b416f0a55c369c1b5c0da60373036fc20d0105a095a8650433ea19a06cf44ecc200440246bb414c8291424f90c92867a06cb851ec256c100110cc086f103d10e3082d04004437010c840f424f90c9286614332a19880ccc06b5067b81b3428fc05e045dfa51f0256c2e5c196c1942095a847a093306d51b8d040042de01265093088f70244081e86f721b54378c1ad50cc406b90a18948283330678837904fe8240049e824c213005dfc100513fc84fe426e013c020b4121049bc4d0c6b7c19c90cd006c50c4305bc02e605e085cb81754328419c811ac88d7422401128a13c10010bc28661035c818850d8686660344027d909f489a604d38207909d417aa286218860b781782175e131a173c1942136c27fa0bc286494617030bc0bd4865046bb21998366c24f90ad4898e04c784ad8869867a830b0650826105d68200243490cc40661040f210d80c4289f64361a1998344419881a1c27da0858413e0ad48aa7026905104573412f425a41a691a6e8662033301ae40d10143109f114230d870ae643320d3688ed869a8331019901a2c068e0280050582f0a18209ebc1990354c1ad50d6c8662033201a940d520596166f04ad445b081e89d306b982ad04bd83330d96891d05088362233386b7c19986b7413e1109c27da156e14361ade2efe080286e246e321b951b4e06d5036c836980dfa0e37020b2191909040aee14bd048308470661103d064a497681921191e862c031c8652837121b951b4e06d9038e038dc9cd410010bc284e90274017a9103c86bc43340ccf86d701c78976c17890db093e2036c81c485eb410010bc2881e4330a333d0cc406680335034380d78087e02f52269c4fb419291b4c86d649d02369c1b5c0639038c01c780ca4862c0c910c160bd5049e4241841689e08c3f837121b951b4e06d9038e038dc25da0c77191f093f424ea1279091c08ff096906e2093b123a1a1f091e096904fa49d884f8833106c1822b0470823308df8200215a909900ae6434d234dd0cc40666033081a2009f48434021c881e820c881e820021b050d8686620333019840d10081e420c84fa891d9050833106b58884869a826e8137017ac84f2082d0da6436b2369c1b5c0718038f04bb4647c441024ec4bb43244114825a417851a3c06b902f5217e00bf4289e0ad485e147ab216a4247a07624264016f8259a132503c924de9181e060a02f521ae50d748662033201ad41ace05d6177f040142b52178926880ae6453f015000f40879a49b183c59267e84da0272813c009e2102a091c2105917ae08a605eb24818916410010bc2934908ed04d450cc406a1036081881185c05ea491c21ae90cc806860276210d408581652080085e1435c847d10bd491e4441f01070282c188522e086c144d7019888fa41a71199c06c40c430435021d081e849fa15a914fc054003d021e6909b40559027e21bc10de286f246d381b541b5c06e606f381c701bdc0702028104bb4142c8578422a0159825a44ba8261a12ab078b24c7c22ea13f20de08da706f381be00a020466263112ed0af1056a451b228dd0aca061503d02188114fc06c445732333834e424fd0ad485e143030303c0c1404fe42f521bc10de486b946d3836b80cc406e606f381c700e04069a0573229f80a8007a043cd2159425da057842ac815680a0204b442321112832521980197e194a0800856a4272813b80f408a7e057321a691a6c8d374331019900ccc0661034a81a380cf006a2029a21228103c843a024ca1074106c041e02828165524f23c5a0ad485e2428f028f80f248f164955a277813be121d0956a229823f886de46dfa369c1b5c0e1e0379102384d78a4f849fa17890de006f604ff21431142c85f2055b82f590968900e0e21102b080312391acf12910952813f109fc89b7060f128b8200a24fd0de086f246d3836b81b4c06dc037301be01b7e04164231011b511be91fa422a012d10b400926086309b60453013f10de48dae06df91fc82f122f59240c4a1e1b4e1b7a127e85e245eb248751c3e8710423101b541b5c046d437c8373c08a80509221f04004200a17850c0c0c0f03050305c0bd486b9435d21af10cc406640334033b80d6a069603648333c0bc085ca0920813f90de086f143792369c0daa0dae06d301b700dcc06f806eb036fc24980416421201188103c88df48fd210e80930890f23fd0400449fa20b8114c081e4236a10d408c80499425a223bc8fdc139409dc07a04633853582e091d0886991f488b70a0f8332068e833206ba82f0a43d0246817aa22e4105a080086b9435d219880cc806a103370347c8a5c11b508b40a2648698d1e86f7a36b86dbc24fd0dbc8dbe46d381b540dcc0dee025a22adc50b410050bc489b604db8105917ac86d8436c87128200a24fd09f886f043792369c1b5c0da6036e01b980df00dbf08fe8105908c448120dbc8da71c3d046d446fa47e908a804b4424681680218c229808cc11b6156e12f6127e846d428ea1150159e12d20804227a080085e1433081ae4103c91e502f52188522e086c342f8019980d4405924427859584eb90f482f0a43d1185c0bfe0310216490d8686660d4505ea433106b982f0a1a350d1c8662033201ae40d8405ea4310217f087a41785233a86060607818280bd486b9435d219880cc8068d03370347c0d2c11bf027f243988c2c15a909ca11b942120277808bc43220ad485e248c28464413fc84d108d601e4913be0bd644db83c59147c141a0800856a42f121478144c845e4214014181e2c89b7026d02f590f3484f108ba07a082b5217892266116c078b228f822ea118504ff213f10c0410224200a24fd1c3c871043892369c1b5c06d9036f01b881b9e06d822f30401449fa1bc10de48de646d3836b81b5e0da60373036fc0dc80416424ea1279107e44de09a245c20a7a14d20de013fa1b4c8da70de105064310a1a390cc81b0a080285e248610450c22a089b604db81368082c8bd643cd236991b4e06e2024ea1279121e08ef089a215a909ca04f103d0214f40a6890a6434aa19886934178913fc84fc4301044d85eb4289908bc842a02128594825a214090dd08daf0deb0401449fa38790e20871246d3836b80db206de03710373c0db042d611fe42c20bc48be7215d0c1e09fd093f42b521789084810e60886844210a3c0a3e03c923c5913bc0462027e213f908da89b7022a0142422248da7037101275091a04b446e72373d0daa0dae037c81c40146e8bff17ad093f437301be009688acf146d0dbf46d70371c092012760cc41a5621de110321cf049e470f2369c371410050bc285e242728217c13bc04f2024ea1e490dc48da7070f02f5917ae05ea461701881144e86c143310d1e835d219900cdc0d1f022f0439d09ca09de2195109f09fd06f04820a369c3734123425a413f90842085f082d04f217ad10d30d73040042f0a16550b2890d405fb820790b0817aa16ac40660cc2866203608621886786208360862082f0a16550b28858305fb85ea8513079284ef04fe83c9214785134369c6d341785181c06090bd50401449fa1bc10de48de646d3836b81b5e0da60373036fc0dc81041024ea1279082c88ff0453012d1098811b6213e09fe4826a1bc5114c0483036a836d8211c134409b40a4f0f35093e4324a17140b8c2efa127e85e2454b83a7c1dcc07a803d703078183e0bd6470f21c411b4e0dae03710373c093a849e448f0120425a424f90c928c9e064f84ad849f21ee81eac12b60bc485f4138d06620d43040142f1212750dc48dc743722369c1b5c0daf06d301c301c3c0dbf06f30105913fc84fe42100137808e0846d45eb218100c0a05a20b75093f42382237d08aa046109690401436f01b8811be842e093b0da6436b2369c1b5c06de03710373c093a849e449fa11c111be8977026204b482d4062182d481834593c10050bc4903346d3836980dcc0e1e020b2410413fc8c1f060f0bd68200a24fd0de48de646d7036bc1b7e06e4024ea1279085c048d0236a25dc25a410050dc406f0024ea27f909f88c1e042f810590bc48da6436c2369c0db206f00389027f9183e2f5a08028da606f381be0082c850104f30118851b41005127e88df42382118c08ca08a7022a81059096886d646d70dcf8200a24fd0888044508db066619ef093e478b03c7c256c1001127c8661033d020790f6812b6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16586 20681 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16586 20681 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 1 0 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scPropC 13 1 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 1 (by decide)), (sz.scPropC 14 2 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 1 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), (sz.scIncC 16 2 (by decide))⟩, ⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scIncC 18 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), (sz.scPropC 19 4 (by decide))⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 108, 113, 128, 136, 145, 160, 176, 193, 200, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
