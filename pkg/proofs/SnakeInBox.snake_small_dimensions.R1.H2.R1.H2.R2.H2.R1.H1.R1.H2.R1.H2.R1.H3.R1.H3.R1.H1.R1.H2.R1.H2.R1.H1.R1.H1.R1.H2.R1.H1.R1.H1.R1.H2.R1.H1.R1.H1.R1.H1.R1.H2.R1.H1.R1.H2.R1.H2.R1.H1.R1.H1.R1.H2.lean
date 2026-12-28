import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 88520417976457) (leaf 97316510998665)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327403610133) (leaf 64327135043605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 135804250415303)) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 105784551419033653416149022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338361987240)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129722695761) (leaf 70926084186193))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 136905775456441) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816731) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4325721)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4571529) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4555191)) (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4587977) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4489693)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 116557896908816)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd10fcd8296c1a360c9b041385e1c67812a298679832cc1a160d189e14c27441ba217911168490a63e360cc09c14c360450530bc104784c0a619e60cb30685824625f9309330b054df263dda1eab04d5824cc166617730fa585bac15d608150b5187a8c3fea17711f64c5ec43f852ec9849985dca6d931f310b9882d0a7593174b06524ab262fc6394905f548b261a361f9a9e64c2c4c59931ecd0416826b24993091104e682324166a0ddb064d8301a5e931e630fad85b6c1a36169b04938789c58020b130f668594a4a9323a1042d4e52612661ecb0f2a4c5265b12098890a4c5e2412113e4985d8824225c9308011dc48346c3f360dd104e8858442f220d9104c48330419b62849844d87c6a60932c0105b2481262f9616b30585834626f13093313c4c582c2c313b898fad82f6c13121e2d0bc8878a25b1309cd04644d6261516168b059987ccc13960ccb040a879525d1315eb06598342c2c313a898b31878cc2e6609330f9985bac46121feb1d284e22612661e329444c9c243cba20898b51877ac2d660af30fb849c265ea21f709d84c5b2419492b0986c0836c4121123098f3585bac140635098f2e85a8a4a13093305f54e4262cc61e6b06b5824cc3e660beb04f585f8c3d8616a29504c598c1706171d064e82a74188635f119788abc41b0216a10f2a87b2c1b960bcb049987ccc19660beb06b5857ac6de135f18b31878cc2e6609330f99879ac2dd61feb1b78c280c4de316a304a985f8a55e30c011db84cbc62cc62c51049982fac2fc61f71047982bcc3e6616b306b5877ac140609530b514edc62cc623b11a388b9c412661ecb0f3585bac1aaa1e55050185a8c2cea34b09738c33c42de60acb048485b24194a0b4b0f998372c59a134718b31824c411e217730479824cc3e660beb05a5835ac2fc60ca50ba98280a47630cf110d885e243f1208f10fe087dcc16661eb290d8c598c7a620a030681859d4416209330f6585bac3caa16a31a58c254c112a17e30b6582ccc2fd520b18b3182b2c14d616fd04a9822542d461e551ec8857aa7a631e6b04b5835ac12660b330f9985c2c15160a4b047985c641a8a08f10b6085e6264630cf10b3187bb43d560dab0bd5824cc3e6616b30bb98252c3e961ecb0fb585bac13e60ab30f5187dc411e238d1048485b241b620ca506c08324c16721f3105a149b4610860c4306584ab463d4632d18b8e87bb245a3091104c44f34619620b709668c35543caa1675044a4e34612620b3106c0820542d421e5497a8c598c2ee608f30579824cc3e6616b305f5835ac3bd6265092a8c598c2de615f3049985acc3cd616eb060d8994614063a518b5187a8c3d8622518f8985f8a78a30b830bf14b1462ee61f709a28c7ccc1b552451847987ccc169528518bd68e5043dfa2c909fc8c5eb43f3a25909bc8c34f4127a173e9dc8c25d43ee20d5511c8c33cc7b230cb305e54b6463dda08430f514964610ba16529cc8c57f418ea1f0d0f694864612661e3306c04ba4612ea249113888355275231fe905fc4aa463dda3291849987aaa452321e104f54f2462f061ea29648c27743da534918f99823ca4923097506a84e2461aa228919d88823ca612316a31788834627e230cb306854bc461a160cb30af549c461b963b118f99831ca562309330b754cc4612661f8a9188c798c17fa25409688c2df42ca535118485824624a230a5b17308326c3d9a21118bc382eb27c230bad0f668bd826c2317ad066e823743da52a118f3187d6c2db60d1b0b4d85dec130e1e2705b282eb41b5a1ecd1e904bf862c522d2105b287b3415f60bad0b4d87e1a7bc30d6b0f998372a6bc30da112f0c78b43c5139e1868c8340c63c3090b10f0c7ccc1ad53ee19ed08209c3c4e0d1b0b4d87e6c2db636c09170c273477813ce191408262259c309890fad85b6c1a36169b04c38789c1b5a2f618b1682c4a6ec30d11041749d863cc60cdb047d82e1c144e3bc104c4836b42c52092d05b28c58614a60b1290b0c226c7cc308fb05b24b9863cc61f9b052d8346c19361f5b041385e1c13120b130496836b270c309551430c24642f9616b305854fe86100217ad057287b94139a0bad1460878d24743171b0ffd4f6861002163304328b0043fbe08270513827341a36089b0fcd87b6c3e360dd10f688232413420c2106604d2863cc63c2105d6836b43d9a2d2104c487d6c2db60d1b0b4d85dec3c4e0b651e90c5b4c16252d218f31824b42c520b1305b28209c1a36177a9f10c7b34125a0b129b10c316c19b60b870f688262414520dac9e10c261c2f0e1f87068d8326c2d361f5b052d82bec13121ed1061482d9277830b8705138cf0658020bac91e0c5eb4148e17c7048e8218c19ba0a6294e0c2d643e7621c1868d82aea7d830c5b066d8db065c021ed09360c33c4194a16c904b84cb06130e0d1b04434f3061a360bdb0f144d30619e208e1067087942518322410ffd4c3062cc617e305f5824cc3f561e7c93a0c36ac3e661fea95a0c7e3415ed334186b28b0043d5a2d4184138d5061a36098692a0c5e4c2ef939418b1687bf418e931418b8982c4a428317ad0f4e85e7414c536418f7682254750209aa9520cd00419e13241844a859524483171b06c34f10612360cc09620c2f4c2fc53441867887ffc2e3e0bbf04844c1063c5a09889020c2d443d820d1897c0c20b41b59378186d682eb477031e2d04e68262267030d290b94826227b030cf11cc08598a6b030be105a84960658020dac9cc0c7b8c13c6090898c0c33c42cc60c09050485f8a6d030bd3063e8340a75030b330b654aa062fca0d549940c2ccc12d52281868d87d6a79031eed06c085eac490316b305594e206126616eb0b514c206144e2c011f80c316c19b60b871380c374413a20dad05d6828a42e9209889680c346c123535018682824f41a3139018b6c821142e320d989080c336c13a22e018bc8826226c0309890f4883302740316d906cc4a806129a0b1f043f879fc580330010f314d0061b0209090b9987ccc13e530018419828cc1625) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f158f198dc5612662c50938ac24645f922b158f4587e2c3fb21f789e8ac2624185a3ad89a8ac2b5c17b216ae9c8ac8a9413560bab0bd58bf9416660cb30b598371410960aeb06c582acc2f861fd906c085ec415f12815846b82f64195d20158b2b82f643c5d2fe584d582eac2f560b33065985acc10960d8b05598ab926bcb099712f2c2f642bed39e586538a79617b2086698f2caa941a3121e5848c8582c12661e330f4587e2c55cb0d810fec85ec43ef13ce586c0827a4123134e59de082eb41136098706c385eec1a36171b051c87d6c13b62dd904c482ac411913d659d52826243eb616db068d85a6c130e0bc70f138f1925ccb093305988a5624ccb09330ff08a91254cb3b1104854c996171208109132c7a841b013c6585268e19258cb08f11a32ccce41a1524658f118ea4270cb1e6306d6830b416261f4304918218a6f4b17ad0f2682eb41b5a2a3911d2c2cf42e7a091c96d2c230c123935a58f668dce24b4b08010bd68798c13520da90bd4836e43bf21f43163c4ea96149a35449552c29a43dd932a5853e87bb2454b083d1e024f2962d6617ab0f764d2961a3224a5863483602714b16630b5e87af43c0520a58f9882f9476712f2585b285dec19f60d1b064d8ef6414b60dd09e92c5dcc65223f449a92c33c46f8a09330fd9879cc2ee61ecb0f358924416a20d5504aa8328413822a41056482a441ae21f71065887c943bca090304ae8d9026f8b0cf10f1985bcc3d560beb04848e2e4658a0c730b3989d143e6616b310e2c372c2ed62ec586aa8255412063ac58f8e825743dd932c586788924416a20891056483604138216c106aa88e441ae13f45851e87f743dd937458448824224e8b1fb30b39824cc2d660beb0bb58a0125a8b1f430b294d5162eea3b8492a2c24cc2de53945854883542528b349104b84c51612163b1105a84f9163c160b3305454d916123217e312848582a548b1fb305a84c9162f5a1e6305118788c688b0b13048e8289c508b089b05234c1161a36167b13c24fe1617ea088c97c2c20b41119378584bd89e1612461df89dc2ce6e4100217ad160282b942dca1ee505f682074650a09cd1de082eb411360d870be385c6c720a39389942cf2145a0a17c69e42c798c540a0d1b04138e41416260a2306318cc1415aa15fb044d82e1c185a0dac9982c2ff4117a17471682c24bc11360dd91f304e41617fa1f4306e68298c7782089b0afd85d1c15aa08bc9502c5dec16ca0dd904974f0162c7a1eec9602ce7e4144609cd18024e0161b621f709402ce2e41a0530058bd68ef04175a089b04c38291c2f8e0d1b04318318c2e4e08c3048e830b46c2139f98f318b5e471f23bc105d68a5e41136098706c38230c2f8e0d1b0b8d88504104e0d271c8c4e3e62f5a1e6306e682c4c104e0a27068d8226c10f60bc70523824741186347896bcc5eb413da09cd14bc4e5e611360a2694bcc798c77820bad044d8261c47820d1b0fa18209c16253279851382c4c170e3898963cc288c16253479840085eb43cc60dcd06a4821e419d20b9d066087e8c3e360a23044d8289c16253db9840085eb4135217a904dc4e6e6100217ad04d4836a42f5209230efc859ec12f60d1b044d821ec77820d4904dc4d2e61b9a2f60925ccf884131138b98b318374c588130b9868d8281c2f693f39984c8280a5e730db106c04dce659c21e62939cc20b417693b3986aa88e4411e133398659833ca46730c8b042c4f4e6162a0d80969cc2624172209d0929cca16414b5393985fe87fec118e2fd8909cc37444a921e34971cc2f6455b209d0931cc932477113a399f08836b254731e6305318318c3f260ad305894d0e618920908921cc24cc3e660beb06b585f8c2cfa0d0297ecc5df42c6937d98b4d8791a4fb334d906604ef661002091b0fad88f6619820c1104c44b76610020b1b063d8330412421e2104dc487661986097d0b294bb6619b61fdb136cc978413113ad986e682c4a55b30b910fe2826242e8a0b64966cc7e443c5d34d9848d87c6c1a36089b0fcd8840241b31ecd05894fd662cc616bd0f5e8280a4eb30969068c4ed663e66090a95acc5a8c3d461f7104788fb245331355990b487a8a4ab30a95048e4e566126629598bb9823c262b30c4d064a87a34110e0c87068d85c6c130e0c2712c04896610021621162cc330412360d1b04cd8358250b30c9b0bc34c16660521f70902cc7ffc1ad6176b0f9985acc1b961e2b124c4ce66139a251091ccc7ccc11e61f7096ccc370c3f61359984f5896663e66399985a583292533336c906c04c6661002082705138346c11361f9b0f8d8374465331611066048a66175a2d4105894b2661b5a349985168262249331e5506ba4e2662c5a0dac944cc346c104d30998b3e85f8a4133328105454fc663e420d80978cca8a411e13719951487dc24e33087b063d8346c2e361f5b041387dec67023048928cc2b24121139198b2982c4a52330b69068c4c4661a960b4b059987ccc11d608f3140c4e8663e66162b06ba4c8662cc61e93052282034196134198bc483292483317730fb58a06611e20b31069882d0a7fd30cf106b585dac3e6616b30479859cc11e20b8905a84b7a612361f1b068d8226c130e0a2712c0487a63e663ee98485834625dd316630bf187f0c2fd62ae9859982baa65d31fff05df823d4187d2ce98fff82efc2bea0c3e9c74c7ffc15ea0cf50b1f483a63ffe1ee70afa8305a6ed309d111648281a76d30d5515b4cf7841a0533698f3985bac4da21ea296b4c7ffc19620acd05228264a52d3093318544c5a612661e6a90b4c77ac2d660af304784d9a65ea208f09334c2f04138208f1144882d4244d30c9d0f8e8b1a63d4622910681491a619e216631dc88ba441aaa0ac9067087b2c13960dcb05e5824cc16661f3306598592c1b660c7305a5835ac19e615eb05a88240c1a0608f10b5182e2412a616c1040882664194a168505bc85f126153160b048c482a63dda1eab0bd5824cc2d66177305598e0a4180237c89e94c20047782089b0f8d833042c22) (ReplayFast.packedGroup 6 0x9330f658a174601a3a43869e8595254870cf10b3185bcc2e160beb048485c642fc60d890ff0859f413121f990fad8336c2db60a8b068d8226c2d360b3304c382f1c148e1e2704398de9416a22e8384ba8217a6d0731030b4787efc58ba3175061f834f46dea2f951d4a824642c16090b049987ccc3c661e8b0535831cc1ad60d810fec83544120617b1057c832443cba16fc9881cdbf46c06255517ca8b5526c070cf10b3185af4137a1f8f10fe824cc2de6090906c487f8413121f990fad8336c2db60a8b068d8226c2d360b3304c382f1c148e1e2704398de9416a209750f1f487f63cd638a504ba8f1726dfb0cf10b3182b042fc20c69187e83624121216f316be824cc2d7a2338987ec200413121f5b066d8346c1136165b043d87c6c198216b11edc4b5f62de609f3049987ccc2c160dab1152834627cfb167d05cc4b9f61b022a411332878ca74fb355d151e8200419e2213d1b1e825d43cea2c5d12168c17419820ac10bb48fcf4517a17b11a5e824cc2de61eab048488a941b12091904c48342c3eb60cdb06598346c11360cf3043d85eec12e20a390f18826e2697b160b152e858f4123128bd86c08f734417b29690f194fcf619e2097904f48360454821e330699824cc16661fb30bb985ecc12e2293d8b4882e242ca1213d9a1e825e457592e3d8b60825c26c7b3fdd04f4857a444792a3d84008ce742f59223d84008db34413a172e9a1ec7d941a1e3e8d069e8ee44407b0b8d052f4ff7662ba09330f1985bcc3d5623dd06878aeb247bb0801067888a941232090b068587ccc19660c7306b5833cc16a20d030ef0821f456ba09090b4785cbc3d9e0dd905b285dec3ef60d1b0b8d8246c11760cc10bb48796256bb0cf11ac082e241b0217b104b84d57610021f8f06578fc74179d315d8fd98582c16a20a19048c87b04163a2a5d8bf98582c16d20a189e2ec7e3c48b92c5d84ba8c5d4187d245d98ba878fa70bb1feb1c5c4a17612ea300c982ecc5d4159d205d8fd9829cc12660cb305f585d2c71720ca499cec26a4175208410efb8b5b413ed259d934e833c2733b0cf104d987ecc12961651065287e241021269d8fc482e24194a245104b848a761aba09029e4ec2004403a168f0f2f87efc2e5e291d104ec7b3c7e3b0dd9178ec2d944e32177b068d8246c3eb60bbb066082624147217690558826e2523b08011eb682b041982091b0f8d82a6c1a36089b0b4d8261c178e0a270f238de94187e0d3d04ba8dbd2403b08010bd6899b413520ba9068787e3c10821df716b6827dc7ada0c690bf08b3b4454a1eab06d5824cc3e661fb3064587c2c16a217190bfe85e6259db0d190b058782c12660b330b8587aac151617190bcc8e80414fa16450f76857a47f693d6d97ca8fa525adb0dd905b289c643ef63db90b8d8796c117616b104a4831624cdb080115068f6b4416a2bad18368330415823e95065783764179d306d8f8d890b411360d3d066d8fed41b12098895d6c7d9411ca38b51f464f6b613d215e91cc689ab43eca08e50480829b4601a0d3d04ba882324d5b080106788598c6d9a09750f3a8f734485a0cc10560836043c660d330b9982acc12660b330f9985acc3f66160b06258252c3cd617b30b3587fac2f560d191c5c87bb4194a089d050185bf412c60d45057887e242d2216509216c246c3e360a9b068d8226c2d36177b04c382f1c144e1e4705b28de9468993dcd840082f74454a17ab0b5982acc1b020ac106608293451a936cd86788ed34454a1eab06d585eac12661f330b5987ecc2ee609f3055982d441b0216c105f08f92412e13b4d84008c1341b020ac106608246c3e360a9b068d8226c2d36177b04c382f1c19b60a270f2382d946f4a098906c48e134689b0d2f06ec82b3a709b352504c688b82609b1e330b9982acc12661f330b598582c3cd61feb0bd5834647172358d8f76822741a05398d98ba878fc1a7a097519864fa363c5e0ccf042f8376416ca2a8d8bbd823ec15f60d1b044d85a6c108e08270be387e1c6f49208d8b2a8272c2f960b330b5987fcc161629189986c598c3eda16bd0f5e8580c3cd60d6b0bb5824cc3e6616b30f198242c2ce63a0d902083602541b3b7504f48f032441b1ebd0b014f03610022af510068c0345f2a0ac1123a4c03662ea085e9006c34f412ea36f517ca87d9411ca16550f658372c12661f3305f5831cc16960d6b1c5c82d441a06099906524dbd618d217e118a28346255eb16630fb685af43d7a31750f1f834f412ea16030f35835ac12661f330f198242c69493b758b318b1d42d7a1ebd18ba878fc1a7a0975048c8c7842c0531758400879346cea21b506604d9d62f5a0a9b146a85a6c2e7a0b3d0f238247258eb08011eda891d619821f1b044d8336c676a09889fdac33c4123227150b0582ec412662cd499dac2734149a3bc09edac2b047d2a1f6504728e2d410be1e4d10dacd394139a09890fad8336c2db60d1b044d85a6c130e0bc705238789c6f4938b5869e825d450c21654905ac200419e20b65138c85dec1a36091b0fad82eec19820989051c82ac41b1209b90fd4828642c1609330b798f92456293a3584008a75416ca27190bbd87dec19f60d1b0b8d8326c12361f5b05dd8276c14b6098916ea8330414720ab116ec8b6225bab0d971edc825241ba139d5853482e6253ab2b55176a8365c7dab0bd90efb4bb5610020cc10f8d8226c19b60a2704c48293469a92cd58b798242269ab1e6316f48d2e4778128d5848d87c6c5bd20d1b044d82f1c144e2a391de04ad56100208411eaa48d564aaa09189eaac29346d292d55848c820f47229255586788598c2c161e0b0685824cc16660cb30f1985bcc2e160beb0545833cc1b0209090b8c85f8c2f62167d04b882e243f312f9584f4857a41b021e330559824cc2d66160b0bd588a9463c9259598ca82e5c1bb2179698cac2f642fb20b4e9f4acbf94454a21e49b4acd394139a35a49d4ac7e2c1096093305998582c135622a5048c492562f620bb106c08a9045cca1e329f8ac33cc3ee1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f33065985bcc12e60b4b0679857ac12120ca50f5185b242f063cd09b4dc33c42de61f8b17a18242265371ed9124d48a6e72160b649e4dc5eec12f60c390efc4926e56362a1a9c4dc97cc2cc617e31b8d8354c5d1216a29b8dc329416961f331dc54ac6e5c36231a998dc79f41405231b8b31897cc2fc6278904998e32c17ee17050ffb8371473e52e1b8b0c8342c196615eb1ed54a86e2bee2cab15d58bbac61d61f851ef585a8c13861ff70fe282d942ef60d1b0fad82f6c13120c7105168d8ca7bd70cf10b75885a4126617890b798fd2c12122af305b24bbae2cc617e305f585fac18360933059985acc2dd6084b0af987a8c4a5616a29875cde245d1216630f5185a8c1aa60ca505a58c464189a1f33058787c3c11e608f10fb887fd45ce1216b8b318c8ac12660beb0bf18b8ac194a0b4b0ba587ccc196609eb05b58952a70d716630b79857cc126616b30f3585bac183626f104814aeae2cc635ab11d5c324c6de53dab8f5185e0c3e1d35ab867887c3c2f061ea30b75827ac3bd62169049987ccc2d660b310b7982d2c15e630ca9655c84ac69e60bf714658ecac4e961f8505a287bdc17323cf305454ecae2cfa1ef705a289d2a4657290b0b314f4ae2cc6169306498b1a24a570cf1120c824245e862ee89095cb72c5196274a9715c598c1aa617531d15c5a8c452209029915c33c42cc6177304a5879ac2dd61f7106528240c2d4616c905bc8254c589527cb8bbd82bec1a36169b0fad87e1c59312dcb8b318798c51962789049982fac2fc61e531c6582fdc3e8a0b1304138789c1a36169b04c385b6c60820dac9c65cba2c3e1d28cb853a8d02a619709091d8487dc27e971ec50fe28e7cc3fed274b950882624144a2fe11c1948d2e60660dac9ea5cc52c10012d4b84e485d4c5b65254b8b518254c1205294b85f585f8a629709d106e88264465312e4b98b48240a6c970d03104c82e6274970cf10b75885a412660d31166a4b12e2cc617e305f585fac12660b3304a58792c2f8a0ca49bc5c24cc3f660d509dc5c242c2c312b8b84e88374410020d91194c4b62e100209d113e9826441981298b851282e4416ca3fd304e84ba2e148608b11eb949a2e2cc616fd1f9c4aa2e194a16a306a985f1279170cf10b0c8582c121609330f9982ecc2de60c730b48824243fc216509d85c7d6c2db60d1b0b4d8261c3c4e250a9a85c2ccc3ee5250b9d1c8798a72170cc505894a42e3cd616eb068187c4c3d452e0b85138eb647781260b848d87c6c1a36089b0bbd8ef0458171f4905b24d02e2c32240b8b318582c12160d0b049987ccc19660beb06b5857ac120633f3868187a8c2d46095311284d7ce13b608c892f9cde2417d539f38b3187e2c17d608f91f79c270c2fc52ef3844d8336a6de72e890f5149bce18b60cdb169c4abce2ef60cc91e7048bce168a0b649e79c2ccc3c1616189a79c7e0c74e635730f514a3ce2f5a1e630fac85d64154a1625040c82c4c123a1ecd10ec48dce16661e0a9eb9c7a8c157235738f75895ce1666178a9cb9c200418c21fa1046c485ce100209d106e882644172223d89d39c78143f060a45045c489ce14b6285905d64b1ce10020af504e8837441b220c110660481ce162216589fd9c94e41b592fb38b3187814188a1ea30b51832943f060d530bf14b6ce19e216630b3e85f8c17d60c1b049985acc191615f3048487f842c8a0d989959c372c1aa922b38f2e87bb2796716eb04f5857ac12661f330659898ca61671e6b06b585dac12661f330b59878cc1b961673191948cce2fc627410f764b4ce2cc61e6b06b5824cc3e660beb04f58f2442fc52e338450835426c670c510f14498ce3c660c7305e58c8ce1b02223384aa832841aa12c3384e887d6443821f9a9c19c36b416ca30338fc385a6c15f53fd3867d8326c14b537d38af587a8a4fa70a1106e84ef4e12361f1b068d8226c3f360cdb06e887844131139d38f3187c6c5bd2089b06168336c144e3bc11d6c8262255a70ca70bec87e9a45a73a950fbc4f34e19e21663054285e7c2fa60ca49469c7c8c7aca3a3504ec8598c4d260ced057687c0c19061ee304f182c5c2eee164f0af7820145ca6097518ba834fa5ca72a530fe788f8c1bb216ae9529cc5d41a7e0d3d1b7a8a64c16a20d510ff08b64c1266160b048c827a41b022e7d069982ec4138a0b330425833e25b270cf10f1985bcc7327374506c04a64e3f660c73049987ccc3c66090b1e7249a4e74261e370f7787fdc15de1e6705b787dbc101e361304828844c62ea08ef069e8c44c6a4a3fe90ff082d443f660c73049987ccc3d560beb04858d98a62270b8d06774844e2e9e23e306ec830ba6c27097518ba823ba74270cf10b318201471c616850f428359c1a6e0c0f0b0785fbc113e27e304ba8c5d4143d27e39ef187d3c47c60dd9051748f8e5e3a08009ef1c9b8c16a217e117ca8ea543ef231750bd88287c1b020d3d105e49b8e3f660c73049987ccc3d56090b11528dbd45f2a09189c71c33c470c63623064082a0411c20ce10f048369c2c2e266304a88f58e3f660c730b39824cc3e6616b30f5582fac1216176b1b31ce2e454c5266384ba8c5d43dcd2a639152834644e8a09031631c2464113a246386ae87bb270c70cf10b4087a042fa21fd105048375c3cee160104b885dcc3ee608f30679824cc16661f33065987aac17d61ff3063982d2c1ad60d0b1c5c8e28c614622a5068c8340c113a0b689c51c25d462ea1eb69851c598c16a231750f5b8fd141a0609990b3e8cc8e194a232386e285f8a7a4709fb0afd877ec1a36089b064d8211c104e0b870fe38de926c4727430454832a4155216a90f548323c4d860cf11b6187bdc1432160b04858342c12661f33065985bcc3f160c7306798bd0c16a2090906c482e24131208f104c6857dc1bb22a109b61cab0c143126c384ba8c5d4161d2ac386788582c3c160933059985bcc3f160a8b17a1824243fc216451d004bd0e176209c50fbc49d0e793a1e25069283714138a3a7d1b4187d9411ca0d0f0f2f8237c5486) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b904814a23e721234b69847c7bb455ae2e4b0f554bc3e2cc617e31195824cc3d5635a70f7687a8c452236809a87c2fac3fd609330f99879ac2dd60dab15688340a6c1f0d551d6282552741f39771107824cc481d220f8f65879ac46562a811a5b4903e2cc61eab1afb835541b960bcb0f99832cc1ad615eb048185a8c3d4609530f2e8d69a6bef226904e087bb416a20c730b3987ccc2d660dcb0bb58255412ba0902997bc33c43f6617730f658dddc1aa20b5104788255413920ca105c48a9026eef0cf104d987ecc2ee6094b05a8823c4194a09991932495de18e635809cbbc598c796630b30f518340c12061f130b8e8ab5a74ef09330f9987aac17d60d6b123b8240a68ef0c5106ac491de2cc60afd067e85f8c6d021eec9fdbc57a43dd92fb7985c8261a6f6f0c2d106c49ede2f5a1e63054185a0c10c523b78f318208c19a60c19046c496de149a39b7849185a32536f09491e2b4c6de41b209ac90dbc798c14b62e61064d8294c42213ab786be82472556f091b0fad8d802456f1f65047282952596f2a910f354d2de55ae0902925bc33c410b20b99047085c62416f298b05b28bc9419f60991064d8855a566f15fd0fac4ccde130e2d0115eb4f4de104e1e27068d85a6c3f3609870b6d89c02426f1e4d06df4f8de187a17dd0f764d8de104e0a270f138346c1136169b0fcd87c6c2db62172921bc7e4413a21f9b068d8209c43ad3fd78434879f25faf21690fb88e92c2e622f3895ebc261c2f0e0d1b064d87d6c14b6217292ebc33c43c4a0dc505e28ad5a43af1e631f6bc2c4c2bfa35969b6bc58b42bfa08749d6bc21f42ca52ad78b318835c2fc60beb0ff5824cc3e6616eb06d588acc2d4520d78b31823f412a61eed182b85a8a76af166906c04ad5e107209090698832e27aaf16630f5582fac4e0d25578bc38f95c19360d9110abc296c13a13e5784c385e1c1a360c9b052d827441ba217911dec4f15e1a92227306e84d15e3d8617e2922bc20042c22091113ec4c15e56221eaa902bc209c144e1e27068d8226c2d361f9b0f8d85b6c7b2f09d116398b8026b2f1f910f3182744105a1f9b052d8346c19360a07041385c9c2f0e0c75160082c4c1b5a0d0d0b1287b4a712f0cf10b3187a14107120979d84833c27e2f0af317a885acc3cba1deb0b514ac5e3ffe16cc998bc598c2ee608f30579824cc3e6616b30f55835ac3bd6227b0b514b85e6d4e3767046f87c041ada166312f38c1ec3db229e70fc18d79c7bce27e70bf185fac16660a0b05f449f9e2cc60d5305f485a8c56220c0a9ef3c3294434e0b4a9af3c2ce45e3125e78f6c8c79c53cf23a70f514c79e2cc62f6711d385a8c1af21779147385f8c6e2a0bea9173cf52c10b625110b8d82734122235f29473c598c19260ca511cc82d2a5ecf09c319d34dd9e72ce1ea30af5832cc1a16356691b3c33c42fa21fd105b84d59e3db2350092b3c29f42f3139678f6c8999a52cf17730579824cc2d6635a70ef58896a4ccf386716338899c154237189133c819c18160be89633c5d74612134678f3385c1414cd38678af48a69c7f4e206784998de9a7f4f35a704e18c2426f4f160b1a8049e9e1b5a0bad15d3c28b47a2933a78b5188e9e2bd60cb306858d4026b4f16630f5582fac637529a79fac835ac434f1f3304858d4025d4f09c311dd4da9e19e22c270f4087f4410621e771f1387b64564e3a271dbd8a29e2cc6160b0685824cc19661eab05f5857ac4e0d2b279a798adec2c32160b0485824cc3e661f8b0f55835ac68f60af89f13c7a8c2bd60cb306858edea744f2b7b0b0c8ecec2c16250918c04b09e2cc628c705408585c638e1ed90b0c8582c12160d0b049987ccc19661eab05f5835ac2bd61ea30b518d1ec7de529c7865a85bf2638f166315bd87b642c32160b0685824cc19661e8b0f5582fac2bd608391f9d8d3cc2fc528c797a387b642c3231e11fac4bd1e19e2166312fd8ffec4f0e0a6d0f6c858642c161e0b04858342c12660b330f99832cc2de61e8b05f5821ac16960d6b0af5820e42d462fb31a79824242fc60bc504a983294140608450f3e49e1e19e22a870f5185bac3dd61deb049982ccc2d661e330b7987a2c2f160af3041c822e47ae60c45145d4aa1e2cc61f8306218ec1c10721e8b04c58362c12661f33065985bac3fd60bab1383cfcec2fc53b0786788598c480e16a30b75877ac126616b30b7987aac17d61e1b057987bb42fc608fd10dd87894188a0b390fa9824243d920b709203c801c3d861eed1bbd87aaa400f2ffb0b314ffee6ff63b7a97fdcbdec2fc537fb8b318582c1a160933065982fac2bd61ea317dd85a8a4bf7166315bd87b642c32160b04858342c12661f33065982fac16960cf30af587a8c2d4609c30bf18324c194a0b790fb84fdee67760d8097bdc2fac6ef709330b058edee3db2161895bdc598c60f61ed90b0c8582c12160d0b049987ccc19661eab05f5835ac2bd61ea30b518d1ec2fc6227b84a987b0c65a20a029a3dc598c3e260b8311598280a60f71f6f0b8287eba7f770c4d041f4beee3f063ef29bddce74c145a2de89dddcfc0450922d8a99ddc24c411e123bb8b31827cc2be61f330b59836ac183631bb9e2887bb243770cf10b5185bac3dd61deb049982ccc2d661e330b7985e2c15e61f3906988a2ee2e6230bb84848e0141b013f3b8f5185a8c18861ec30f764ecee1b8a09c31c408e7ca4677093305998da6c2f160c45069887ce252770981055485aa43d5209a704eb82e3c3c0217010b3682db465360d8912ed87b642c32160b0685824cc1966369b0679857ac3fee1ea30b8282fdc69e6389b059c823c24bb70cf10b318798c58b61ed90b0c8582c12160d0b049987ccc196616f305f58f16c16960d6b0af5824242fc61ea30b518794c178a095306c18329414061f85043e82d942ef61f7b068d85c6c104e0d270589837342ca5365b9e2d87f1412661ff70b758896e138616a29e2dcfd2c2bed2c5b8b318d3cc50b60b2511d54a16e19e21ed90b0c8582c3c16090b0685824cc1666) (ReplayFast.packedGroup 6 0xca4aa60c2e343d7d64c186788598c3dda08fd06ae824642c16090b049987ccc17d60b4b0bf182a142d0a0ca4aba0c33c42cc61fff04a682d3417c60be70ff385edc10ee168f058f8357c177e087f0b3f879fc3fe217630671906043dda172f32c08340c12061f7d06ae833f412ba09190bba8582c3c16090b0585824cc16661f330b5982ecc2e160a8b0465821ac18e617cb0b8c8d83c2caa70410f9482d5c171a7101040a5c10644be2f8104c38361c1a36171b048d834ec15760827069387c64ab020801060082b04639e09c10b488330418de1e51042882d5c17b228f2aac0c2e34102965818f35835ac12661f330f198242c12320d190ef48929283031eab04d585eac12660b330b598582c3f561e6b0515859ac15660919068c8340c12060d5d26408360418d21e7ca640c22843d4229c6aa40c2f642e5d6481853e829a473c178818f5585eac126616b30b0587b2c156609193f80c2554705e2264b780c5dd49e03225f2d805dc0615ea570186d6858b48e031e2d1dff82622b603082d06d68261c170e0d1b044d8209c2f8e5d0186319b406ca020a62a680c226c170e0a271285594062f5a1e6306118588c77dd6901848e8208c162571018bf082d42a20309ad04e6826247d821791041a821d29c031eab04858e5baac031e570afa8317a8c03345111525e806a4020b650f3182b143e922298a900c798c2ef60afb068d85a6c104e1f87058983734175964018f6c8240c7d1e4000ac00c2fdc3e1e08b1055c5c0062c1a08f11a8585caa80030d6b127f8defa5fff082d05ca822324fff2e830b2b4effe5c161e6295ffc7ffc17621f7104b88d3fc45a609e912f78213253ff160b04858342c12661f33065987a2c3f160b4b06798f2fc194a09711a7fc78e43fb124ff9dac8a5fa71ff16f304f98c3fe12661f330b0585ccc6eff0dab1abf49dfe19b61ebb04c48289417221f589ebfc2a6c6fb2091c9abfc246452fe3fb69cbfc588c1239297f848c89d64533d217f86788329412960d4b0ba5824cc16660cb30b79821ac14e60b6b05a8824241a061fe10f3e481fe15920d509fdfc33c46b7e09089bdfc79ac1ad609330f9987aac12161eed0af4824626b7f0cf105b58eafc19661f891d64486fe15ea20569f5fc24645c660be89b5fc32a4155216189d5fc5dac2d66167305a848afe2eea3b0a9e5fc371419f12cbf85318d2fe1a360bc6925fc7b64517d38bf85ec820da517f0905129f4c2fe1ae2353f1f9fc5dcc11e60cf3049987ccc19661eab06b582f2c4e5d2d3f97cf8798a6a7f1f2513af494fe627e0db69c9fc36541981293f900f8298a627f215f191f484fe5c7e1e629f1fc8a7412312e3f931f8bf7c4d9d263f8b618248c4ade1e36991fc9d7c2ee223df0bb98fc5c5521243f8f6a85b543d2a0995101fc24742c2a0cc097efc226c19b60b8705138ef04574e0dac91efc5dc42ee61f730479833cc12660b330f99832cc3d560beb0b9582aac10d608eb06b58342c3dda38b9048c834641aba0a0311a78ac5c141a3fd706a14dd7e124626ce93afce2e417d62ec911b34cd7e13f615fb068d8226c3eb60b871de08a57e1b5a09cd1a4c4857e46ce2f190fb985a74153a3aae9d2fc226c54bf0a470be38887a44bf1e6304238291c1a36089b04c38336c144e3bc106d68be7e139a24b89bcfc807c2da9279f8f5585eac126616b30bb98582c15661771048c87cc4533f09e906c04c67e100236751f4fc5984563d2e9f8f198302c17d60d811c5c87cc411e22f190fb9823cc19e60b330f99832cc2e56086b06b58342c12321f31198f4ac7e3cc20cc0998fc30044eb217c1063482fa41aba0a031c27879f2623f08b104788bc642ee6166910c84987e2cd21e69150fc3604643f1de90f764887e2f5a201f11e78298c2daa1ed504ee821741239201f91d285eb27fdf17ad0f318788c14463bef848e85d0c162533ef86788287c3d6e0c3f0f73824224bdf1f3106c04e7be127a0bfe94f7c24f42fbd31ef99978262243df0c9106a84fbbe2cc61f65047285fbc3cbe08df042f82954651e1ecb06e582f2c12661f33065982fac1ad615eb19f94ddbe1a3a091c93b7c246413d23a0c95b7c24cc3e66160b0b99836ac72dd356f92b98782a4adf15e91aa74e5be475e296f848c877a41a321e690f764b9be10ba0d9d0531499be192a088c9d37c33d43ead2a6f8f4a8247264df16630b8187c0c19452c6f85c585e2c12660b330f198782c475d206f84e2833e27f5f0b330bd94bebe1a06338f06b5836043e660c691f7448ebe1b021669068c4b6be19e21663048487a142fde089f05d788abc3e712eaf8fa1821e26d5f262f04f48cc32755f0b330b9585832655f0af504ab48abe3cd216691e404b2be2c4608550b46492be2cc617331f4787ccc15fa2a4e9f97c5d0c2e7a0a629b97c25641131272f97628340a765f0a1506604acbe192a16d49997c798c3eb616db068d85a6c130e1e2706d682eb42c5a31609f17ca23c6d9d2e2f86e6823d47781262f848c8281416a21e1906a887b045b261fe105b4490be1a0a09189c17c35542f820d189817c5eb412360a9b068d85a6c178e1e4711d28318a679f15f5184048f3e2f8e26cf059e8318a6b9f1eed0be18aba4135529cf864885bf2639f09c10be0879f4108a0d989b67cd93c2cc526cf8bd68291c2f8e091d06318267410c52ccf8bd683254105a0ad50b6a836b41b3a0987048e8dd3e1a36084693a7c5a5419813b4f860a82b52569f0b2305894cd3e3e6a089491a7c598c15261f1305064d53e2df20925057c4e53e105a318e94a7cf4dc4aae250a90a7c813c2fc53e4f8b48824cc1765364f9d278258c611d3a4f9a878bc3a549f1feb0bf14c93e616609c105a84f13e11461ea3060287f0a489f255705d64e13e2cc61f13054982432409f0beb0ff5824cc3e661ecb0f35836ac5d89338f8f1985ccc12661f330f358e1741a05398f92ab8b324486d318f857a8955c1b593e8f8f1985ccc12661f330f3587fac711d328f8f658372c12661f3305f5835ac711f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e098fd9831cc2ce609330f9985acc3d56090b0bb58a98ab41320e914f294024e8121fa73104c219caae21f9106888942c4a721ed0ba04c59f4cde20919068c821a42d3234673cf8857a4596d50098b318798ca5e21fa70b3e99bc412320d19043485a6414ce79f10f35824cc3d560beb0f7685f8c10ce15e90f29955c43cce0b130fe287d148be37a0113a55e7c62cc64f210f7687aac13560dab049982ccc3e66094b050587fac66460be8ab78c3714194966f18b058242c12661f330f55835ac9e421eeca978c344481e234a104e682eb41b0e17870fc385c6c1936169b045d8296c15f616590f6882d9412b20866a078c2004118a0cc51b108b98411364fb0abb8c20044e8a34c1065387ca441d2086705ec955c45802250b04c38ccdc1a361e610b308f102aae3080105138d8dc11361e610b30890a292e30801324087e9c9d620d0313a2879ac12d60d6b1a60824cc16661f3306538ab4c17d6097305558286c11e6090b04f587ca441d20919068c87ea43cd20a9d053382d141a2247b12ed88b004104e0a27068d8226c3f364fb18f8d87b441ba209a1158f51ec62cc6346704428325c194609c30bc685de42fc62d6904b8576c6694209cd05d68261c1b0e17870fc38346c2e360c9b0b4d834ec11760a5b057d831643da2372f05b253ac62cc60c7d0b8e822741a32160b04858342c2dea09330f99832cc17d60c7306b5857ac2fc608671a608240c1bb20ca704a987ca41a220ca30fc88325c3da216332f98c296c4a220c9b04e688442ae634331271891cc6e6620d031db4835ac2d3a21e8b998c7c74113a204906aa50cc6c5a25930be98d34c412ba0d5d1c30534c61206328f06b5825543e661f5d1a88564c6a462763104818ca3c1ad61f330485824643eba09552718c2e342bcd763184ae8357412321e0b058582ccc2d6608cb0be590d82a4631eed0f55836ac175609330f99832cc2ee617f30b0582e2c3e961ecb0f3587fac1b160919068c8340c120663d105b45bf4613ea0d110f2c87cec11760d1b0b8d87d6c104e0d8739e8c2eb4a7a32d3f06d658f462cc651d104aa83554aba217e3057e8d902aba316630b4987c4c102a08b1065c835c43cf20838a8e8c2e34102a16550b9a8d902bda3166306ae823f43cba09190b058342c12660cb305f5857ace5a317e30f898328ac5a30c992328975441b4a096516008309c2c4e171b064d85aec2e761f193da8835ac2ed61f330b598242c2ce609191a608219c3dd20ca723a8c7e441ab17b51848193c843efa1eed043387aac16b209330f748c2a2baa316633228965441a0609032790859f416a62332aca8c7ffc3cd60d6b049987ccc185616ab0f558242c3dda09190fae83574156a1fcca328c263498a21e6b06b5824cc3e661eab04858372c3dda09190fae8255298a34f211b6782934192d6451aba099644e0a20b670f0b85c5cc9217051b9f099e449f224c6106818240c2cfa5b90a7c8c2c0c1b3e09ff358859e46166e09770fbb9d442b7235e1136c893c84190a17670b0787fbc193e099f3f705b6463dda1eab0bd592184f10165918f3187ffc2e9a1f4d066685f9c3f6e0d1f0bdf825fc98c20d032790821f43dda304d0f55826ac12660b330b0587b2c141609193d3082fa43d4216550bba857942d5a28c10b1a5924619e21663358885824162e0a012ef0879ac12d60d6b049982ccc3e661eab04658242c1b961eed048c87d7486c16b118fff9cf84ea224311067f9a442862369110f8b8593c1bbe7ee0a688c20542ca975118fff87a9c1bae0cb7053b96c84e7416911a6308340c1206087d0b3e87df4ac225e118b3187ffc2e3e4be0bb08c226c12f55611840095f842dc21ee104f0857842ece4f21182687bb418ce1eab04d5824cc1666160b0f658282c12327a610f748259c17d21fc50f50833642caa1775055d857941a3617fb049a55f862cc65be13f708583c97c15be18b3187fbc97c34f212af05cf862cc60bd10b9b823dc98c25de186818240c9e42167d2af0c7bb43d560dab049987ccc2c16094b0ff5834642fc616993a605fb862cc65b2139d09298413c6096d0fb19d58412320d1906349dd841a0609030b4c903841b021e330699824cc1666094b0fa587b2c16e654c106aa820545e2a2495104b87ec281c31ea13eb0824cc3e961ecb21b05dd863cd6096b06b5824cc16661f330f198232c1b960d810f5090d86cf420954beb0c7f2c18560a6b04ea93202eac3160b068582c2c12660cb30b59878cc19e617cb2a609858612aa0d55047887dc4178216a106c05d98610d20845068c8d5bc11717a61848c8346413d224a4a530d31841a0609032a309e2043dda360f06ae8a18298c31e6b32c08aa42a8c37861279091186171a1e1ebc30c7bb43d5617ab2430c24cc2d66160b0fa587b2c15660919068c831a41b021ea133d0d56042ca947a1b5d082fbc2e0a0d6eb5d0c7c14110a0daeb9d0c33c42cc61fd10418830242eee160105809ea843d5609ab06d5824cc16661f330b05879ac1416084b0ff5824641a0609032790859f417d2318104a98f2faf5431eed0b2e93c843cd6096b06b5824cc16661f330fc58232c12160dcb048c834642bd21f5d0434878dc12aa1655051b85c14102a177506c6884fc15ed4f218b318340c1206167d06ae823f46c895b21867887ca4d24217d10fe885ddc12e217730479833cc12661f33065987aac1ad60d0b1f1f87bb2d24316632c109b084984209e304b687d8c15ae54c118598340c120632f70499878cc3f960c2b05358360413aa29cf26408354454ca0918b610de084f1014c218f76996041a0609030b3e99302f04317353de05608618020c691b7a8346418ae0ad70b058242c5f5e09330f99859f43d560d6b32608240af78359c10f35835ac2ed66581049987ccc2d661e330f558242c2ce60d810f768246415ae08a11248567062cc60d030481859f4a98264c10f55826ac1b5617ab049982ccc3e6616b30b058252c1456166b041582acc12320d1906ea836041aba169926409d3062ea6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e25211c8340c4e8a32f1103f8fefa847316990f3e82da418d61f3304055d0e6b5320ba5052f85eb417ea47d9281c85f7c403e7158a81cc7ffc2f1a1ea30f75885a416660b310b9582aac2d9a080ca3ecc360c8bb217df0bc68290cceb22e17183d82ec442d61f71197887dcc2d320b330ff982da28bb316630f82822143ede1faf04589db642fc678d905f582ec41266177304b85db661b8a5cd906819cb64194a217f05a582ec4528972d98422834e43cfa0d1911b9821aab9b30d6b05b587ccc1966090b0ba59c6641a3178d986788598c2fc60beb060d824cc2d661fb30f35857cc16a20d03048487f84618167598400833c42f1a0a432a4c8b85c3f5e09090fd485c141b120a390fdc93566184216b0baacc598c12c617ad0b9a9796417ba29ef05fa9c566192a082d066a82234182a397eaf2cc598cb73217df100f9d664b53208850fd782914cf320a5f04589916415261e0d059585cac12660b330535825acef51645986788340c4e8a7d990f35835ac16d60b510424824cc3e660cb30b79823cc2e967b98abccc325419a967998f218297a8f331783052f5ee664d820908adccc297c2f1a2d3311958240cc7330933053585bf2fb331e4304c987834df52161abaccc20042f5a1ed50b6a83054142a393f048e52666132a0cc0b8ccc34e4194951998f8d8b7a411361e2d066d95ea45c5e0988bb4cc226c1b366699840085d8417020b60ad4cd85a48dd216f5112f9f9a411361f1b337485f7c2fa60b050b9a9e262a93316f31c35824cc465578998b3188afce6320b51248c99fa42de615f3049985acc1366094b0f358306c10220d030481859f4133274c10bf15cc662cc61fb30639859cc12661f330b59829ac13d6176b04819a4642d4609530b7e5a4662f1a0a5ea48cc33c43bc267e9048483324131209cd05d68261c1b0e0d1b0b8d8281c13b61ffb240c835ac16d6176b0f99832cc2d6608f30ba5859cc1aa20ac904e4825c4194a1e310fc2823229033080106818240c10fa1f7d059a8588416aa0cc104d095fa6105a0c74b3f4c33c42cc60af106c487f8413121e2d06d68261c1a360a073f74835443f6608730b3989d1412660b330b59829ac10d6176b0f3e8240c12c616fcbf74c7c449dd23e4f0f3553ba612061f7d064a831d2cdd3201f378051ba610be7ae98b2a87b2c13960dcb0be5824cc16661f330b5982ecc2de60c0b05f5836cc3fe6178b063982d2c1ad60b0b1c5c82d441aa20d032db482414ead16f69858287e3448d1776985a8835441a060d053ab496da619e2166305489f1a4121209450f89859f417124ca92cb482462ead30cf1068c87a642d220af10408565a6194a0d1905f4829e419720b68b0b4c2f74de0229eebf34c336c170e0a2729e88ef02ecd308270f138346c2d3609870b6d8b262d4d30af51227529a67a4645a8b934c2c143c7a3eeeb134c34f456d23a42be34c598c1a7a3a430f658ca3c12660afd14a5511a67d3e0800bc34c33c42de61ef3049982ccc3f6617730bd983544c9521f70b7d4c7ccc3e554fa9844d95ea2ef5316fd048155ea664f21e62b3d4c226c170e389939d456ea611360a4725d4c807cb60173a99dff89d82a7530cf1044287c143f5e1f6f047887dc41a623e48aad4cf48c633e45a9952f8226cb3530cdb2b145a6a6dd520d18a4d4dfaa4123171a98f828d5fc12cd61a98f828d5fc2edd7ea9bd5483462bd5315f522845baa616a2276f1cb78fafc3d821fad05b45eaa63ee208f10550837041b0172a9865482aa4129e3b7b0f6c9cca2b9530ca9149d8253a99531ff9050282fa49a5164a9856485a42895333110bb95e2a619e21eeb10b482ccc2f120a4b06a2582a62d8609b110445fca6129e17d30f6c9cca43c317729844287c1417ee1ff70f6c87864d653160b119d8782ae6530d05120554ca612361f1b068d8226c130e0cdb3b80534a616d21e18ba94c78cc3d566228b294c7b2c1b960bcb049987ccc19661eab06b5857ac3dda35090481578a613b230beb714cdda42f694e29857a882daec5328990fcd558a6170e7700b314c20b4191946298fb8823c4b4530cf1069885cc4561172298611830b4111962298f7685c541b017c29b41482ed2b8531e6304c28361414ae1f9f05b2820b4149a0af511a55a0a66a820a06a414c32841b0170299c5c8de2c17d560298be991cc4fa6236ceafe4d6d241aa16fc99a5f859ea9f9363c93be4c92bc18fa338eb3e4c7b2c1b96328f049987ccc3d560beb06b5891dac7930d5504aa85f947a715dc9a3989f4c4f1021eecbae4c3454790155c9868a87bb2cb930cf10fff8220419020a810fb08338415c216090b538369c16ce0ce70bf38305c3c2e17170500834043de20bf10f6c9f922e5930d112ea454b26185a1625061187b4af99324910fd9821cc18e6167313a296d2412660b330f9985acc171a0acb0f5582fac11960dcb0bb58240c48ee47490fd687c74648147498f76825749a215b498fd9831cc2ce62745049987ccc2d661eab10e2575263f221ed0b6a4c598c160a79490f768797411fa72d0bca4c598c3f5a171d0b7e8254c1945514990df8b002c293093305f58e2e2fc93090521c48274c2fa638b9064b82fac3fd609330f9987ecc2c161f4b0f65836ac69820919068c8329c3f521f292fc487bb43eba15e904338799c17b21f05057a9fe2486c21ee6bfc4c79348a115f89853485a743cd21fa715698299c168a088504fa83444bb62098d0f26835543dcd4389ab9887b9cfc1234c1065387ca441d24a89324087e9c55a6718904c6925c2e3130c4d308493ac41a060d6b0f998242c13d60d190f3482a7414ce1ea3064b822148a114a8994f29a424c212748933788902c3f4e0c970f2698822e9130801048c834643dd27509064b879348a1216a5044287c1414ce1e670434857a43f4e08670f7687aac12661e6b048187df43f2208d9055d85aec1a36171b0fcd82c6c7d3e3bbaba84cdb3c1aba175d1d1551426633e3d231d2f8fc02d213098d2bb8821f4b41261099600955c410cd) (ReplayFast.packedGroup 6 0xb330659878cc3d561ff3068582f2c1b020d19048c8e5bc3d420b690ef287952e82b0cf1047887dc411620b31124a9eb945d3e0d811520824cc116616c90f3985fcc2c160c4b04a582cac19660ca5068c834ac1a8a0b690efa8590c3bca3218bef2c33c4c5ca08f10fb882cc4492a7ae5174f8360454820933055985b242c16094b0f3585acc194a0d190bd585a643c8a0a6932608280af5cb0cf10550836c41232090912a28582ac5cb17730679824cc19661e330f558342c1b020d19048c829a4643d58e586788598c112a1df50fd6825742c1a0c0d050187c4c562e0d430424835a4720147658f3187e443da21f9b052d8346c19361f5b05038209c2e4e17870416826b4aacb09cd0f668262416260a251cc88ee2292cb1675058a82552a2cb1e630416826b43d9a3ed6af32c7b4414b60c9b0bc39c992accb1f3106348bc628ccb0dd104e88364448ad6a65868d8261ce4cb0a4d17c05499619e238b905f587fac183609330f9985acc2ee617330af9823c4db4a1f70b432c798c149a27a6b832c33c4b74a1ea30b75877ac42d209330b5987cc416621e330b7982bcc61755ba5867885e0c10862ad719188ea246cd2255114449b6963e624da585988ac22eb4b4e05053d556963cc6091b058d87c6c1a36171b044d8261c2c0e0cdb05138b004b9495ea58b3191294b3721ea31f9d87e0c2fc63d570ff58306c12661f330b5985dcc2e6615f3231457296105a510104d687b34162615fd0597512962dd61deb049985acc3c660af317eb542963e320d58b052c78cc156609330b598582c2f560d19048c879a47f6d47258b6d8ec2c2d361e27160052c96108a08690b5c54c96ea724468b192c798c19b60b8719c085d343e9a16acba92c7e4458655525840087b542daa0a1513a756496b84a2bd71ea59f214436d51258400890fc2f594125848c827a4475d5e258f1982acc126616b30b05879ac2f56358d068c568962d864c84b512c252c16967225849987cccc44b1e3304798242c93515c259ea588b9c536e2510ba12c33c42cc66dc504a683534169a0be70bdb8797c3f7e087f0b3f85d8c19c67a052e028897c1136201f0afd82dfc2fa60d050b97837643d9e648120c087bb42cba2cceb6e2d53143eca08e506728239c116e095f046f8337c3dbe09010f80829b41ada75393d029701444be089b100f8256c2f760a7b0afd85c1c150e17df0be983414402a7cc5baac9c4e2b98b0ad5060a93316123a0cdd2642553162cc6418531a285c0c3e060b170bbb825fcb80a225f100f82ffc2fa60d0506519dd163d7e16eb0af5877ac12660cb30b59878cc1a160af32e2258d1619e2514530a285f443fa20c310fdb879dc2de228bf2e028897c403e0af70bc6836daa28b161732e4585162cc674450b5e87af418fe16032e028897c3cd60d6b100f824cc3e6615ff0f19823cc12160d05055f971162f1a49a8b622ca054988b36af1f5f5d1163cc64f850ba682eb4170e089b295c85dfc2fa60d050f9782f641bb217573c3c8273a9f0b5c05112f8807cd70a09af05ec8241493096b858be990e1417b20b2f06829b612870b0b0522428355cdb0b72850bc685bac3bd67329049985acc3c6669858579926a2930b09af0f6b8376494f2082ea0c2c2af43c2e097704ff82414b50a0cd705578376494f217cead42c2f64155d6a8584e882184198172858bc687a8c2f0608431f175f216139a0bacae42c5c6c190e4c858416899bae90b1eab05f5891dac90b1e2d1b19512162fa60d051eb182d441aa254f93b82879ac1ad609330f99878cc12165d04bb82c240c1a065ed11826974142c160d0b0499832cc3d560a6b0af59e5243dd95d059a80890bc9a0b1ec1045083602aa0b16f304f9857cc12661f330b598582c3cd60dab060d9f812820b16bd11065f816717209033b028340a9c0b089b3d025d81658c62d7cab02c2e1c144e2c0112855e816144e7ff8ad02c20042f5a16d50f6a85a54152a0c151ebf83302b80b62b93a9c8b004104e0a27068d8226c13f6580585239d662d00b0ad504fd857ec1a36089b04139ffe658027e68affcc340cdff34bf90b3153fe677020dacbbfcc281c2c0e0d1b0b8d8261c184e250ab5fcdd5e4bbf14bf9babc8c262e7f31ff905028259c2cce4d0132fc577e62cc61fb313a2824cc2cfa294ab2fcc5eb4148e17c711e78807c3c462da50531547e63eb60cdb0b6d8346c1136169b05e38291c479e1e27100f9b402f5f34d01295c56be62dea225f3f348807ca5f3089b0afd85c1c150e6938ae7cc335411b20c1504fe82472a9f34a791eb182d441aa24179054883244877222a523bc833f448ee1eed1826835ac1b021f33048589d628ef309031f47835ac1b021f330f608fba2a6f30abb0b5d8346c2e360987046d8309ce7a1757984818340c11fa32a4a2bcc33c42cc60903068182a6413321e9916a58329282f30beb0bf587fac12660b330f9985fcc2c160a0b0b99836ac454a69a8a53cde1e4e4f338b905f587fac183609330f9985acc3f6674798b99857cc16a273b906a85e1e6fc120b5106a8981e4454a64812610581e61b5617ab0f9985acc13e60ab339dc5dee617d61feb049987ccc2c16173306d588a9472dd73b9867887f842fc23992a1dcc33c41b5617ab0f9985acc13e60ab304848d6041b0179b985648b8f2b3731eab06d585eac12661f330b5985dcc13e60ab323145bae616a20d510ff085f845b2566b9bd5c91ae6127a094ebd5cca7bc45495ab9844d9aae619b60b8714af82eb2a57315fb152f58ae62dea225f3f349d4e4113615fb3acc5d2e6b67208f0aa5cc7d9411ca09010f80835b4b53168b98f31830cc3fa60b12a85cc2cd4be7217fb144c8b002be730bad146082cd29e7308f10fb8968a43e42378b0b795ece6108a0ca4ad9cc95cc3ee56b3991529f8243d5617ab06a8824cc2d6617730559934e67e320970ba9cc7c6c5bd2089b066d8289c5a7e3bc0b49cc2fd4927371590bd65c4e619e274393acc8807c14be17df0bc6940e44816549905218346442d6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6339e6826b42c5a1e2d05898262411b60cdb056d85c6c11360c9b0b5d8291c2e761f190bac835643d6a09fd0552824747f226994b9e6c798c3e5a1ecd041a82c4c2f6a16250afe8341c11b2169b06dd517362f0e7055064d8584414b61ed0b8e6c798c3e5a5564b0e6c955c437e5165043357b3616d26ecd8fd682fa29d9b16632266833b43dc6177735668293417fd6acd867885f4c64de16eb0ef5885a4126616b30f1985bcc15e61f7136d287afa899b0a4d39268217c187e1eb70b0f828fc127e0b3f0b87826dc18be173f0be991d34f699674dbf3a975328e9b0bd906975ed36c69a083eada6c27441ba2161104888aadc1001634d86979f9d4e2997d4d8b1382c4aba9b0801066085c841b021e3306998ea245e2a0933059989254d119714d840085cd43f224765213a85844a71a4355066085c841b020d331d448bc541666249524465c9361002638d04a6821dc2d1e0b1f06af821fc3cfe172f05ec87e448eca16110488820b4a71a435504d683304106a1795371485ed41b421607048385c6c193608db041d82624144a1e28a9c6dc1544aad638dbf4699634eb1a798d06878207ced19758d86eb82cdced19658d86a787e7ced19798d8be99c194117e165f05db826fc111e091f38465fa3612ee0cdf0eff85f4cf269768db34695a36bfea0db6b346d2a34156e095f04ef9543414bd4a8db2469b234e0ca08bf0b2f82edc137e708cb646c5bdc2ffe177f2806836fac91b17d32932836faf11b0c0105609b1d2d11b160b2446c282c87e9708d8be999c34fe1a0bd905975fc36100255a52efa82cbc2e42329923b259c363c663a8904998c8c42dd6750d0f515cc361a166984a986d89d442d216a30f519d4343dda1e5d1b345d4363f5a2a08aa86c33c42cc6500d0fb28239412020a6d0bef879542fa672690f658372c179617cb0b3a8816412661f33065985acc2de60beb05a5833cc2bd60b0b0b5187a8c11e21f71052185e0c166217e304848254c412e0a03211c83462a01b5265383298a54b0ea7e14affac33c43d0217d10fe882bdc6a7e0d710bb982bcc7e2e09330b5987aacc7eb1deb16c850fd617d20918befac7f143bf15df586c082b04e6694df5869d82aeca14955f58bbd833ec1a360c9b069d82aec14b67e54b8fac58b42bfa0c74b0facfe4412fa0b34bf7ac59d4cf924964b77acb16410014ef58ef482462edeb0d5910e0953d2cdeb0c95307a51bd612ca2c013b1487b42d5eb082d393283254f85152f58bad82a1c105a4c850646983d4124617910b38553d63f36177b04c387b4416ca0bad06d685d24665e3040b07ac20b45f6e7264bfbac20b4beeb0c9506465bdd688d25c85058d5ddd62d2a1f3d0b6a59dd67172477585f587fac12661f330bb98582c2e6649a8b1bac32542f6943758f268de7afaeb201f3acc575d688d25ab90f8d535d688d2201f2e02555d612223fa0b2bac7cf419a94575a234886faf2eb08010bd68309caae2171b06d482ea42d764750bf3ac7cc442d262752d3a539d611e217730679824cc19661e33308a569d63d4608430bc187bb455ae3668b13ace5643d5542758fff8242c7432240ab63ac3154f0ea38b905f59b0d43fd544758fc896352f0eb57b52c3ac2f64c0ea0b2ea43ac21d42f6a1f950efe581d6acca3194a03ac5eb43cc60bfd046e983544d9d77b5b83282cbaaf6b733506d2858cc10660a3331da92ed63f3e73b5b8328247aa76b1edd0b9158ed610021e632cda926d42dc21ee10b448345c112e1ed13b1482c4ab36b1fdf38328597a936b453520da946d62efe7065045f506d6e3aa76b538328223c137e58b4bb5ac20043cc60d4f0bff91a541626082706138289c3c4e0d1b0b8d8226c2d361f9b0bed87c6c2db60cc106c883684d66958b584008798c162655a504138309c3c4e21bf06608346c2e36169b06c8836843f3617db0b6d9acd63da20911136c5ccd6b26a16bf0f98823c42ee60cf30499832cc3d560d0b05e5910d28a6b1dff3c9adc1942d7d59358400940d42e8216e10f708578415121689044b87b443f36085b068d85c6c140e08270b7d87fec3cc60c671b6b82c4c3d9a0d353d2a878d2d86b09330f998582c3d960dab221ac9d641a3209190f7685f043eba1e54a81ad1154c3aa71d50f9182edc3e620be50478830dc2ee61f730479833cc3f220933059987ccc1966170b0565824ac1516172b0555823ac1ad60bcb0f2a979941a2258e50feb5c7562dee706505db5875610021e63366a85d343e9a0ccd0f4782d7c135a09870bc38346c1936091b05038296c19820d9104e885e842f696cd5b26a9d454123d74d58b98859a45e3164d5a46a9d4542cbd78d5868885df2b1ab77f9041685ed291ab575504479c194d92960d58669877f281ab09b1041487dc416ca08f30fc289662aeab475533aadd454137d4755a72a87e44731e705539329d45490a9535585d68ec2c9ff143558f318246c3e360d1b044d87e6c19b60b3b051387b44e59209110f8c826244efe1e2d0afe8c6dafcab1ed106ac834443e314e55ba8a82cbaecab1e8d063a8334c3dba1dfcbd2ac25f43c295a5585d68f4a4130e1787068d8326c3eb60a5b2e2ac27441ba21e9111685d1563e32098905128356288ab16751f9f99f2450520d54a42ad7e541b7d705584008261c932a0d1b06d08f102bf2b5ea5059791d943bc20d112b4a85b3c3d4616a306348d4042c161e0b0485824cc16661f330b8587aac151608eb06b585c6468f6256705a15a65612fa1634a4cac261c2f0e0d1b064d87d6c14b61ed1048882624144a3b88ab4ac85a41b8223a6a34ac798c2c66083305198353c2ffe2057058958a56135e7e152b328dd848ec96c95860087cc417ca16630478882942ee61f730479833cc2cea0933059987ccc1966170b0565824ac1516172b0555821ac11d60d6b05e5879543bea58e5044a85834181a1fad04ae8224c66357515bf0a83004ca2b1f31047885dcc19e609330659878cc3d566115974f904561a16357ebf0adf794e82a17730fb9833cc1266) (ReplayFast.packedGroup 6 0xb29049482622f2071f1b1de98226c1a1226f2b881c7ca415ea7e02b081c316c19b63d96bf01c241480055e03b5328246adc07089b2701c2e1ce4c97603840083684f4067611176c5e80e10020da105d082fe294077a0523929dfe4a6aa089b04c38361c3df617c7068d85c6c104e17270463904f2b007092317ff8dd7a900708010bd685b943dca6f6ca001c33c4a9fa1f610b0485a9c1b4e0b67067385f9c3c2e17170f6c9d7f4a35a0aad06568369410ca0833051997d7499f975fd84009d4e48e4a42fd06d28219412ca083305198b00499fa082706138346c2e36425d043387e6c2fb609cd045687e4413121ed10f14858441b420cc0a17ed4d5473ca416d21368219a99fb096531ee8b002a9fb08013b3e9fef417a20889064485cdc10ee0b77067b87e042c824b7d04e98369412ca16330419828cc3db263b4adbec7f5c1a226e7ca5bede5f41a221fd70b6c9f6b4d2fa5605044d8366c1ac20c370fc8909f413a1797dbf3e925f4d2fb0bd9061b525f6ac0a089b06cd8358484fa0dd0bf3ec7b64fb595e7d8f6c9b272dcfb1f91213e87b42ecfb08010b7087b842bc20a890b448345c112e46f52a3e989f617b20c66a13ec7e6c14b60d1b064d8209c2f0e250aaa3ec798c3da21f9b052d8346c19360a07041385e1c799236d706335fef63db26bbcafdedb4b4a6a96fbd868d85c6c140e08470ffd821d41a6a09fd1d5b5aef610021e63385e825342e9a1f4d066687edc3d1e0d1f05af829fc10260a13345e826b4130e0d870bc38346c2e360c9b048d8281c158e1ffb04638296ca57a7fdd0f9787e442f6a1ed10bd08ca62a57b17ad05fe82f642fb254bd0f1a834d43f3a177caa5ec200417fa16110ba8921d4198168bd84e9858cca36970bd84009c8f4190a160f0ff78327c133e663d249e8369412ca2c0104138309c144e1e2705178346c2e36089b0b4d87e443f3617db0f8d85b6c3da216110488833046bc20988a49edf6b4a6aa0a2f05ec909b2827b67ed268e5f8f62f5a0c2d06118223418c60add1367598f6f47a0bd905175e8f682da63dd16009f6b44a15723da74e8274c1b4a086504b2858cc10660a33241e5d0f6104e1e2718cc8346c2d361f9b0b6d97152907b5f9d2b469d774b9ba4bb533ee5ff76130e1787068d8326c12360a5b15c559f76f7ba595d0bff5ef762f5a1e6331ee8b004177a1fbd3fce58f76104e1e27068d85a6c3f3616db1e145d776100217ad0f3182b942dca1ee5060f85b7c17be0bed05898209c184e1e27068d85c6c2d3617fb0fa38581c2db662dd04e6822b4131217910bda58b7617fa1e353c6a858d2b9bb1e63346e87e7c2ffe0d4f0eff9dad4162616111f705a376e76a605d3cae82ab4195a595d3f4697d7610021e6305898209c184e1e27068d85c6c2d361edb0bed85b6c9aba6ef506c8836848dea1e2911685357610021611061091bd411922e00bcaeda574b2bb706504df5a57610021e63252e82734115a7935239282c4c13120c270bc885c6c8dea17db0b08878a41b426ef4a52ed0974155e082d213687ab284bb08010f3191c94162633410413878b41a3609890f6d824448dea08c906c883084dde9605d84008210493697f9dba9282ababf3b168f058f8357c10fe1e7f15008209c184e0a270f138346c2e36089b0b4d87e6c2fb61f1b0b6d966743c5a09890b97824443f2246f4accec2004437e172f0fc887b442c2209110660826241b421e28a74edf2742d1e0b1f06af821fc3cfe7dad394e5aa7619e60b0b24d45ca76a6aa54812e36909b42e5d7c9da9b69a9b4b1396c9d8b3a99f249f9209553c4095722893b0bd914a75e2764f6e17feac4ed1c743f3e6775304e82f642c5d609dae14822143e0a17af0bb798294bbea17b104f48c1628e3b48ed3ed699dd4edda1ea50bd28319417b217d92f0e9e234fc2a088ea68ec798c19a21f51288e97ce43d9a2d3f05898a144184626cea88ec20042f5a1621173787852bc3b788d05579efb410024eed355c9c9941136098706c385e1c3e3617c7068d85c6c193627b70fad8276c118e0a5b33f6940742c22091106608262410e23b88a80ec200415a2179106c882624198209cd046482c84a17167ed90a088c4447817bed840085eb43ea26ab904168226c1b5a0a470be38261c1a360a07056393bb44f6e5b01203a831d4172a1795048e89b3cddea225910a087c3418422638a776df8541b7d76eda3769e234fc2a16bea376c2004a9da1e4f042087904f40a472529aa8226c2f0e0d9b064d8296c1ac23c28aa76d71b4ceaa5355213693952b1db0dd119cc9695291db08010bd685b943dca16df05ef9f6b4dedb55753db653db62cea67c93f7a93f24eb920954bdb6d1c94eff209890bc8878b42f69536d840085eb42fa67c6d3ed69e5b42dca1ee50b6f82f7c88ea092ebcb6d25b41bae70650447525b6c2da0bd935369ded2c2db766d2e36505b6130e1787068d8326c14b65b4cbb36da9b4e0ca09bf059785afcb4db426d29aa5a9b619e24a6d8be887f44186216f1129f509b63f2245ccbe36c2cdce7695c6db53491994631e09cd0fcd878b479c1446d840085eb42dca09e517c2521b62dd615eb0499832cc3d560d0b277a87bb2df5b57ad05598ea24794957ad8f1982acc126616b30f3585bac2f5616a30f518d1ec2e3a35f0bed6d46b4190a17370b0787fbc1a3e0c9f04cf828bc17b26d2d1cc7526b618d20a691e40546b6b55a0bd705078323c151e178f06278293c4bca0a4d04a785f4cb9515aad8b319bcb42eda1f6d0b0b879dc10da1e6d05b18238ca95a0a4d0aff552b62fa63f590f35825ac1ad60933059987ccc3c660ceb0475823cc13d62b58b796d3b342d4e0da705b38339c2fce1e170b8b8a79486594b2d8422821a41a323e4506cc50cb6c39a6d2d0433574b63e8a2eaeb696c7e448b9a612d068d87d6c140e08270b939c734135a1e2d116891d92c25b08010fcd85fec124e1ed10b08824441a226ef50bd082e84985a0c270b138789c2e360c9b0b4d85aec2e7616db3a2a530b62f5a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b330afa972ca8d671ea30b518370c10861eed0f55824cc2c16279f0bbc82462b96755533a595b2ce3d56090b1abf5d2ce679e089b0f8d857ec100258ed312996952916766e30b34879a4543e0918a059d478c6afd7f33848c8346413d215e911575dcce100217ad21ba8807c152a1695101f87b5296670a1f0f1f830fcfa6608a533ba5f4ce729e0d2f0f6c9e4cc3e0a088504779ac0c10dd79338b9f966a411361f1b057a91d4aa26709050f6c9c34c9c660c3f1674956a29c6744d33a698287c3c7e0d2f05ec99dd471d253292cd487e441136093b04bd9274c85a64fd30b058342c12660cb30b79833cc3ee208f104d897c4c11de0bb10bd88cfbc12620d80a7e9c20041232357f0f74823bc3f8a5f132a7a836841a360cc10fad82f6c157608270b93937d4142208d9264187b442bfa520110db9630a93a70cf10f1985ccc5e2a09330f99826c42ee6160b04a5827ccbe2609190477825e411e20bb1065285e2467dd62d3ab329f79285a71eab049985dcc2c1649a8a669d09b4bf7974d38afa8c67aa9a70d2f05ec98c4a89a7394f05ec834bc2bea4a68a469d920498c170d3b1a98287c3c7e0c3f0b9f85f4c15ea474d069790d4c729e47538fc8820fc1002674d0410820b47f661ed0b1a9c57d4eaa543538f8d8226ce75227610b128982aeaa745532aa9d4ca488d1655385ec8e53a8aa717ad2994966a4113615fb0b8382a1c148e4153a8928b33c19ba6e5385fa932129ca71fff38098346412324a5306ba8340c113a7508a529c58ac3e6652538479926a2c4a709cd051a858444a226a85056a5314e2cc617030f818320c1bbe0d3f0afa98e4c2ff20c650f6c97e4c17fe17d33cc957e4e110a1e6f3b3085abc3f9e7b9323c9cdeec88d17b9398409e40cd727089b0afd8291c403e5124b1c9c7b64a65244692cd48226c2bf62a5f05ff85f4c160a7993b2498228ab32716630fff831549a261703058b87c5c2eee08f70b278367c1bbe097f067f87ca46a2a6a92ad49c27d4f4096a93848294a4a95270a631ff78318aa5271ed936498274c2c66549305ff5b24ea1260bff0be99524e3d4664938b75857ac3bd60933065985acc3c66730ca849c2934729e0af52d895fc4e17ea5802af89c7e443f8a24652a7a89b3c1a360a233d008ee22b6277265213685aba962774b9065c5cc4e3ee244a9067c58c4e13ea75392c925f44e13ea0d112c765b44e3bc208c8a689c598c3ffe6013055e85af43d7a1de30b0b8245c3cee0d770fc782a7c15be0c7f0f7f821b43cda0b63047187dfc3e521ed9140a832bc120a42132a56857fa842716332c098580c3cd60d6b049987ccc3c6608f306e598582b0270a752d56969b4b8d970138f359c8941ad560138fff9c40c11fe0aff060b8285c14ee167706c785c7c3e3e1f5f05df85efc3db27de331f1c2f64115d43e385fa85a32fbc71fff21d190b8c2dfe17d329715578e55ae2550b2f1c7a8c2d465da31a3d85c742fc6095305015478e2c160d0b0499832cc2bd61ea30b518370c138635a6b371c342c514e0cb30fc18df4ad5c7089b0f5d52b8e13fa16dd046c54b8e3ffe0b05268150b8e8cc66ce30bfc95c0ad9c7090533ba9772414ea60e323329630c3ffe08af0fc89610ca7060dceb071c200419e21fff04d29940c3eb608db066d82b6c1a36171b044d8326c3f3616bb0f8d85cec115e1f910b68834442c220dcf0f8c833041ab217210bf487ba42dde09191c7f9ae0c1762160b06858242412660cb30f19833cc7ef5466385d287e94154a09050fba9d0f43cc61fff33ba919943f360d1b0fad834ec115e5ba30fc894e0c16260dcf26fa87d14158a1ee90537826241232086906648342c5afa0cb31a20833ccaa055ba38fff822bc3f2215fd3a9294e0c3e3143a38fff9068c115d5da38b318582c121609330f9987aac1ad6347b1a2b87bb2d3470a21043c5268e3ffe1f430537822c4197d41a38482820042f5a1fff0fc887dd4bc460d6504d287e9411a265030fad8236c19b60adb0b6d99dd41a36171b044d8326c2d361f3b0b5d87c9c148e173b0f139a48c3e327d230f2c87ea414420d19178c9bbd42c16172105d0824cc11b21e3304fe83604123a17310fb4829bafa4717ad0f3182df41afa0b13048e857f411b20ddd069687b4ad24708010fff8356417426ef505609f854197d5e23af81820042f5a1e630fff82ff4ceea538306e79610cd48651c30b7f9beb4a61a71c33fa19770c3da21f9b042d8316c14b60d1b0b8d8226c19360d3b04238209c9bea0d470ba3833ec3e320ba105b287d64ddea08d304fe828842c420b13048e832f417260d93052e5770e1002082104889bbd41312172106648360418d2093116be8d102e38741c304005470e10024ac320e1c2aec13760d1b064d87e6c10761ed1041082444ddea098906d09d40a958708013fa19630c3da20821377a82e84abea0d5905b287c64d172173b064d8589ab1871f9b052d8346c19360827067d9a2e416c97f43840085eb43cc659430f6887e6c10b60d1b0b8d834ec108e082726fa87fec3e320ba10fac9bbd413fa15fd0b10824741626097d052982cd2b28708010f3187ffc3bc20821377a82e841ab208d9058c87c642bfa4b2d0b9d829bc19361f453ea65a90e10021f5b046d82b6c1a36171b064d87e6c2d76173b0f6887c6410420d5905d09bbd2b0870cf10fff87b143f8a16ef1c7f9ae0c176209090b228329412960b4b049987ccc3c66090b3d305ae0e5e2a1f711a329e982a70708010f31834443da21f9b042d8296c1a36171b064d87d6c17b6163b055d8209c2e4e09db051d822ec3ff60d27067d9b20c154a0da505128589413120b1305e682df42ca608c930fa879641a421eb90b745b20eba064c838f319a2e416ca08c50662826241626172d0afe878a43da608d91cb9827e4476d5f038fff95c0c2dfe17d32e8155c0e3ffe1f05044285bbc14de6b039c7f98294b37253039abf98c0e1a160cb30679918a2ba071fff0b7f9340ee0ca0cbeba81c2cb43c5155038698823c2ca07) (ReplayFast.packedGroup 6 0xaf11ac082e249eda0d710f90836042d223faf06995196e2cc6611b0b8187c0c11060c830b718377c18da096d06b187d8c15ae09d938098897cea727a05044d8256c2bf617c7324982a8c17fe5e9b069f825d4d51609330f1985bcc14d6759b06c09d1aca3361f7304798580c16661f330435831ccdd721e7cbacdc33c44cd22e911dc88355415920dcb048487ccc4aed519bba358a73c11e63b11124857a6e403e23cf152f8298cee360d25244d879d4761677f929aa8261c1b0e1ebf068d85c6c104e09db1ff79a06c2bde0ac1124a827143ee23f3d18145226ed51609030499878cc14d6731b06c09d1ac539e3890bb8dc897cf40a201f044d8256c2f8e23cf218d8298ae63726690f5f87cc4e001431b9d859dfe4a6aa098706c387afc1a36171b04138276c7fde681b0af782b04492a7312b08dc598ccbd616bd0f5e82b7c11ae09d9390d878fce0263f590be990aacb75215feb90dc25d42c060d6b185987ccc4cd232b2b60dc270490514c1b85fa998a2e83717ad0b61833742d46091d068e921b2d03708010bd68798c1982169504d083354182a091d0f6e8208c18ea1fb505898b4fc3c5a1fd5042987d0c13121eb1046450fae2de609f3049987ccc2c16377ebaf5c25d4bb9155eb844d90aaacbd71ed93cf5517ae1b862966bcf5d4aacc1d661eb0f6b85f4cfcea0d56b0f5d6bac71720beb060d824cc2d661fb30bb9857cc11e278eb0fb856baee1d608f30f99831cc1ad667cb05a885b043d822f18b675c33c412120be11ac0859443cea1690bc75c33c42d820931128c85942e1d708f13de587dc2c1d7506b2fb599dd4c2d55f6b8f55836ac2f566275049987ccc2d661fb30bb9827cc15661f7106c0833c41b62484b0484575ae19e216630b798592c121217892425831cc14e61f330659827ac2e962a8ab0b5dc04cacd6746b06c0878cc126667cb3545559ae2ee61f730479833ccc5ca0933059987ccc196667cb0f198302c3fe60c7306859a6a2e8d70cf1047887dc43e420aa13d728246417125dcb0485541ae3dae17d337d683604eb560cf10b31823c43ee20db10bd8926a4f5ca160b04858342c2f1209330f99832cc2c960b4b0af58aa2aeb57177305798fc5c126616b30ef587a8c662e35a6b8d5dfaac15e63f170b5998fd2fd570cf1047887dc416620db1048485bcc126616eb19b485a8c3dda1e5d12a854aaedf961e572e5550aae19b60b872b80572aeceea17972795966e4e9aa50ab0fb88bc5419e60d8106598342c52dd50abb79582a84f5ca091906988b192de57311f06ab53cae3f2e472b0600994541aad472bbf15878cc1a662f15049982cccd0561e730bb985fcc2c16094b0505823c41a320919389582fa43f5a0b693ef28355ae2570cf1124a825e468320cb0bf15d0b4c1b02682b0fb887dcc19e662e50599832cc4b2a0b970ff98342c17960b45068c824646afe0b690f508215c2d3a1fc50f2a82d94551a0956b415c2a84f5ca09190685832cc19e608f105988355adf97701333ba99f2ca9f247cab3e5c79d48f97538b26e55ef2e19e20dc10b60824c41a322d7d04848242c15925dcb8f99831cc2ca14dcb86788598cce9617730fb9823cc19e60933059987ccc19661e3305d98302c3d560a6b06d987fcc10d60c7305a58342c6afe0d19048c9d92cd1960c010f6089d6418d20be90b28835742d220a0304e4879f4b197169306525a32e2cc662e506c082da43bd208a1044e85944140608110b7e85d4c4b39674b847887dc4d2961e33069985ccc12660b330f9985fcc2c160a0b04f98346412325a4b06e082a84492a7de52f665a52e9352160b0485824cc3e6616f306399692c90961f3122795d92e19e20aa106c087b04c9521650ad25c33c411e21f712025824cc3c6649a90f058242c16661f3304b9831cc90960909065882b242d821650a425c33c4171209311f8c8594280970cf10fd9879cc2c1649a9068c824641a660dc1055082ccc196217b305788a4f2a7170cf12cdc98bcce31608f10fb8834c42e627ae506c08a9043c660ac90b64824cc7339718b8bb9833cc12660cb30f198342c72dd6e8b84008310412827a053345c226c1b3615fb04b09c22ad5170cf10fd985dcc16a20d51047887dc4171216c10f9082b245481548b846187d0cd201448b8f3585dac126616b30b399bae2e11708010bd682b942dca0ad5062f57c2e100217ad0460826a41b520ba90bd48375c2c1e168f0fc78593c10821e4106cb82764120a7b73390587a942f4a460b248598bccb2171df706ec827da921717f71469877dc547a6b730407878b418a2535535c18261c13623cc0a305c353c2fa65ea50bfb9d694eee5720bb3ba9a7cc8be6440b2cdc9cbcc3bee080f0fe282d94608a177aa205c5fdc87e61ec50efb833c4144a1fc50b128c3f4101e73a906c48e3fc11363fb50484829ec13d20bb11edc8bc543c6242d3273a8223a87e70b65138c8a34c3ef63db9068485c6c3cb616b0a2f9c353cbd4a6f730bfb5a7ce154a78f30bfb966e4c5e609f7046289d841136097b39798203c2bf209b10fb88bc5419e63f111cb75cbce71fe60a5298158bce10d20d19178c8b5f42c161731049998b943c664628a279deb941b0178f38f3187d14a6aa537904c38346c104e0b130efb97dce2bfa0b58b7b9dddcccf520a7abbb9c36e47b720d830f188d562f6e7096127028366ad6e753553d028261c11360d1b053d825ec104e25a4b6b9c20042f5a0a512cc999ecc1b520ba906eb8583c2d1e1f8f0b27879042e1e15f5048287b648ce54e73844d857ec2e8e1f3d1597519ceceea3ed524398353cf8e61f0504428203cd60617f6be39d66a41136175b0efb87e44df660a250fe2859c4932a7264b439c7f146f094873b7d690b4c3bee40b3040787f149f666fb38fc89dbd29f672e170b82922cc2fed67b3867898ecc18120a090f3b85ddc120a1ed9353658ece100217ad26299bacc15ca16e50f728279412820bed040e9580418be0bfd2cd48226c2bf61747066a94bd43e796eb3a89985fe418ca))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66678b4b9664c88d21eb6ad33d7e9c2d1e0d5f0fdf82dfcd8ce0b572cc9915d4187d6c6784ec9fe9c187e5467bb3d82c14ded263a727e3889a412060d030499994a43d56360ebfd3c2c14ac755fa78b319769c2d7a1ebd0aff8300c3cd60d6b049987ccc3c6608f3048590e9ac74f0b05293d50e9e160a1ed924d45769e3db242a735539e69c3cae59932b009851af34f61a706cb9664c2e1e15f528d3de5d43bed61a7a3539ba9c88d25aa70f6b5ba9ecd4e4d130f6b83414c05166a7ad5385cfa8d4f5aa710df87b5ab54f0b052efd5aa9e2c1e1fef062b9664c8aea0a1ea153d6c9c2f3e0b053a3d9beea994f0b0537d69d6ace8f66a8b0fb897a94a4f66b7b0478824ccbad64c7b04818340c3d560a6b05f58825cdff26d491e959e2a2b64f09053809901ec8f957327b6b99661aa64f16f5340258c9eac4e4327b0138354419220a9121dc9b89c12661e6b0481891dc19fa17eb060d87bb4166616b33be485ecc2be67426b713c78cc176616f33a135589e17a638b9125782fac2fd60c1b049982ccc2d661fb30bd9857cc1aa20c9105489d09ed9d60d80aa13c7fe4af8d64278f9293b1cf04f38b905f587fac12661f330b9993f1ac04f1fb30b39824cc2d66176b263d53f1e3f661ecb28e355f1ebf925b4928e387b2c13960dcb0be58ca3c12660b330f9985acc18161eab0ff9835ac16160d0338e387eb4113a1e19045082fa2e38f246313175471e1aaa638704aa5071e2cc63d630bf1929e482f14ec78678827c4143e788124639531c12661e333ec39dd1c12160b0b0f9985acc18e617cb05a8827041aa954c784d987ecc2c161ecb05a88e0bc102148c79b7a9dd1c3c6609330b0587b2c1a32095505349aceaee8f7d8706c08242c16161f330b59831cc2f962232b9a3c598c2d7a1ebd0f3b8235c2c060d6b0bb587ccc2d660dcb0b398c93c1aa95947aee48f58c94f241791c5c5451e2fa63a0eb0a3c20042f5a0bfd057285b9417da081d32ba8317acc8f0cf10422821a41a322d7d0485824243e660bc51ccc5091e19e20d892a238242413ee09c53d9c5511e16225046b223c5d147b714447864a95fa2f08f0beb187f87faad08f16630422821a4df0d504784e682314119140478f3187f14e3ea229ab7c3c32947cfa2322bbc3c5bac3dd609eb049982ccc3e66086b0639835acdd727986b1c3c2d44d8360d50bec3c346412326587063987ccc1b967f00b2c3c2d449a0a0d50bcc3c79f41a0559878b3196dec2ff268870b8187c0c3dc609e30bbb82b5c13b26493055182ffc3e0a08850af7879bce9aa5c872092836041a1633393a355721e3c661733178a824cc3e660bb10bb9827ccaa063d80b443c7b64f80e0a7521558226c2bf6170705438291c19e25607238383024f6f54707ba838315c16ae67753afd87b5cdf5a2e172169902cc916608570b8287e5aea0f59072f039a894df760885336d5641ec9267e0705bf85f4cf4760aef0b8294aeafc0f0885295d5781ee026677533e55381e3ee2694b04785581e3cee1f8f056f8235c12ea1e3f38098fd642fa615ff2103c807cd2717c078b319601c2d7a1ebd0f3b8235c2c061e6b1c44949eab00f0cf10b3192fec2d0a1e85069b8315ce8f66fbb0f828221416de0baf30529d3541b0217b104f488b4a97f7477b3cfd82d5cceea75fb0f6b977eedf5a240b3ad5926a2ebf71f0504428215cd6061f96bcfdc598c99f656fb20fd8357c19c6677b237d507eed51609330f19949ec8f954efbb15c8897c403d56fb8be99b9ec8df70b7f0f828221415de0c6f30529d354824a0d81068585ec419663f14a67dd13ec2fa66e7b2fbd82dfa89f770fb3545824cc3c66527b263d5c3ee2cc60d5f067197deccef60b7eafbdc7c14110a0aef06379d354af75677b8bba974ea8ef70cf13dbdc2824d4d95b7b8bba9eeead6f70cf12cbd823c43ee217b105d883604126209090b79824cc2dd616a30f518370c5d4d597b857985acc3bd616a322f587a8ac2f71605279c9e1a48c515e7b99278eda2dcf738b912849aa2aecf71e330559824cc2d661ecb0f3585eac4e5d4a7b8b7a85c3ae4f708f50b87549ee1ad6176b0f9985acc11e61673283d531eee90a0902ba3dc252c1696174b049987ccc19661e330479829cca0f71f712c1d823c280f76a2537dd99dd4a9f16fbb86788598c2d0a3cd2abddd8294532621ef06c05eeee2cc65f0b2d1d95d6c2f6e0d5f0fdf859fc19c60b5704ec94cecf3760975061f82414897579bb84829176cee760c3f395d91aecdd76089b3f5dc291c2f8e293eb75dc798c19b60b8706d682b4c8e0146bb91e78226cb5770cdb05c38289cd0c972bba15d94aee18de72db0f9f50aee11861f43265d93ea4479d4cbb8bd68798c2c460c231a22512ee2f5a225f3d028807c113617c711e78298c2c46091d0f9f8230ce5b60c6ebb9dde2041aaa095513349acec3bca1f3eb59dc7bb4ea521f5d14b454cee16fe17d30582904ecba777a05044d85c1c150e649322ed85a8c2d866e53061f91cc41aaa095505ae882a2827742ab04ba8226c187e4e3b8b8382a1cac776493331dc5a8c2d866e52bd1dd1acc3e7d5a3b86788598c150a16850f42834dc3fde089f0f4f8315c13b2703b0bcf85f4c160a783bb51283292b0770b5106a885b047e31703bbd6d8287c12ea225f3d028226c2f8e09053c409876c8bb60d5504aa9376c2d860da3049188f0416de0d1d0f7687d74752a08f8a6edc9b3c2cba1eed0ef28787a8bb71ecb05e585f2c12660cb30b59878ccd53961db8bd68298c18c616c3386d8788c123a08c3336dc787ce5b60baebd6dc2414abd67cdab56dc2004184269a2b96dc22c411e2177319489c62af9b70a470be388f3c403e0a630b618360ce1b665f905d78787c11624b12b86dc5eb416de73130bd88588c3c3e091d188f8230c175d575bb1ad879dc2eee169704ec82414d4d94b5b84ba978a2e6b70b053ad582dc2c6b70905232d50d6e11f60b871de0836b43cc673a913b085b4c5815455b8678825d4bf925b491f9f8d49416a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8d04ba9873aa39f15fd29645873e1aae449d05975fb3e187e6e4f0b2e87eb42cc61fff06979f83c12ae42ab044d94d54130e0d1b041385c9cbc9e08ef1c7f9e11c2bd209190b058782c12160d0b049982ccc3e660cb30f1987a2c12561eab046585cac18e60b4b06b5833cc1956084d0efa9453c14066d4f065285a4c2fc60bc33d875b53e2cc60dc504e285f8cdc4e33ef0f8982a4c18020b310ff287832a29f1e630fbe99304a5923140af27c7c146ebd6e4fa0279d55c3dda0d19048c87aac135617ab049982ccc2d661fb30bb985ecc15660d2f3f078255c85561e753b258226c12e217070543837041b0209e92b47823ba809f0d1d36c7834643cd20a69043782b3c110a0b450697837648556089b13a585c1c150e17c704e69abdc52f16d8f8b058782c12160d0b049982ccc3e660cb30f1985bcc3d160a6b05f585e2c18e60b4b06b5833cc1956668eab47c7c14fe25668f8bd68598c3cc60d2f3f078255c85561e75044d94d5444be098706c3824741a36171b04138349c961e0a030b7e85d4c12a61e53065282c4c3d9a7b0f047787c143f8a1e230ff48a5e479357b0f94ff8affc2f626e26a587c598c3cc6087d063e85c7414fa17e305678794c1bb20b130f66833145a8a6e0f0437823bc4bae0ca506228affc67dd7e0f85ec8ccdc5f016e0f8f8287f148be1760f86788598c94ee0c3f0f1f8f58cb9ee5e25257b99204159e47f70b058242c1a1609330f99832cc2de60beb05a5835ac19e609031b409f3dc2fc609570ba982d441aa20ca50fc48cfbcf3722d92a3fbc798c1a32091914bf89d643f52089d0f34823bc1b020d0323d0821bc15420d6b05a2834bc3e660dd90fe2823cc4e320b6504b885dec11f61e31068d8226cba5a0b0704438209c2f8e5af785899abde17ea7e3ca57bdd55c1a32091932c38255cf9ef65530697573de3f5a637704818fa3c3cd6096b06b59234c12660b330f99834bc159e0c0b0f5587fcc12160dd9068c824646afe6ea9130f823bc12ae47a1043787f14168a4e28b1bbc33c42cc60d5d047e824642c16090b0685824cc3e660cb30f1985bcc2c961eab05a5835ac19e664c1068185a4ca9a60ca504ab82d441aa209c90be28ad7467dd4a7785c68598cdf6e15e30436879b47eb275570f35825ac2ed60d19048c824cc166616b30f198302c3fe6167332c38235cd88a394eb7dbd82dc1a3209190f9f8598c896e5e25395b9eadc3dda1eab04d5836ac12660b330f9985dcc12961f4b0f65879ac141616cb0ff58340ccd6e16550f5091adc1b02089506e082bf412e217e304bc9632acd6f17c1040a51ade3d420be8bd5bc22742d3a09691132989a2e56f640104818ca3c3cd60933060587aac17d21eed0f5085a742ca944b786ae87d743bd23e8f1947859542f820d80b05bc582c3c16090b068582c2c12660b330f99832cc2d6616f305f987a2c2c960acb0f55829ac17d61df30465831cc16960d6b067985f2c1a06090335eb97fe498f65e37047e908dc87ae2595341b578de19e216633aab85bf43e3a175305a985954194a0895065085a8412e20dc910a4508de2cc61fad04ae823f4c98247490b2a85a4c17820ca5136085f12d06f166320eb95d5c2c721fad0af4825743fb264c123a48da6c2caa1693054982f0413820c48b5ebc598c19c643d705ab95204729d43d7924882d44cbae1fad04ae8595413820814b2ebdd55c539e1f1d19a785952d3af1e331f478c13412660d5d18545075e19e216631c7f9e11cc80263570b058782c12160d0b0585824cc16661f33065985acc15961eab0535877cc11960b4b06b5833cc2f962477068195d5c3f5a095d326091d242caa1693054982f04138226c11a1c55d5e2cc675570b7e87c742ea6095314ff859542f620894b1abc3464123215e904f488abc729e1f96baabc582c121609330f9987aac1ad63f590f765255ea9820d3eb8abc27a42f62354eb0abc23d4ecad415785a29f95e42c265f8af2bce5bc8f416e579abf8e5bc1b5d7657a15594664113615fb05239dccab4af0bd904d75a95e113652b8a52bc2594a2917257847a9c15aa4af37bb0bd6820b41b5a098705c38346c11360b0704438211c2bf64152ac2bd31ec2d216857848c9961c1a3170578bd683254a64e7a052e02836741136170705438291c17ea4cc4a3cbc33c4e64e09d306d2821942cca09651600858cc4e32082706138289c1a36171b044d8266c13f60b470f3d8321c3e361707052391d9c14ea401705288276412ea1e75304b9c22c862e429705ff857fc16fe179f04829781a852f4e1706829325cee8a326ea64bdb85cc92e6a2537dd5925eeb566fad2f529381ab12f0801064a998a414e23b2f056a5825e100217ad30a394c5c135217a906eb8583c2d1e1f8f0b278353c1a0a77732f5285fdaa62f0cf1328b90c5e2fa21fd10604828243cee177739ad82bdaca2f511705ff857fc16fe179f04829c04ccf955117a70b83414bc2e649319375785eb42e6e17ab1d830fa9c2f3f590f35835ac12661f33068298892b42f669906788598c1a0a7c17054285a14f0757c17b7d682004b02e0cc10560858841b026e533a0d95e62b02f080106d085e8498357017bf3a83604bed671aaa00bdbf9c3cae599330a35bf9ecfce0dd70b4b9999c437d67e78f6c92f9c1b2e599328d385c3a97cf7ae73cf39579cbbce1ed705ab99b9abbcf5993223485cfc187e49e6aaf3c2b5cb3264469069f5e79e11ae59932234878fa93cf66e72cc9911a4143e0d0506979beb4eb5642d320599e39c11dd66e7862b82c14d9cd7ae7b3b398b9ca5ce21bf046b90b9aa5cf21bf05ab58b9e8d2a1ed6a173c2c14437e0c573673dbeb4eb5642d30bcb902cc10ae78e78bd69924c3ee249a90b5187a8c1362160b0b61824cc17f20beb0ff48ddbcbb45676790df82b5a8ecf166328b385c0c3e0616e30f718278c2eee164f06ef831b41ac60bff04519c59c15ae5993069f911a42bea36370b575c59e13b27786a8b3c33c4b4ce17d10fe8830c418120a090f3b85bc4497d) (ReplayFast.packedGroup 6 0x22af062285ae29eff0b8d293297722aeff0a9f0fb6878fc8f2e5b7f85c682afad6ff17b739bf52dfe10421710b9bfc33c42cc61fff04a683534169a0be70ff3821dc2d1e0b1f0f2f8357c177e1fbf043f859fc3cfe15f10ff89857c187e7b3f053a9d6fc17ba547f04c69457c16fe1633100f8291c113663252155509fe1b020811045085942d8ff0a6906348a87ae8ff08110b28551fe877e0b7f0be982c14ff7e08d523cb87b641aca6325044d938eaff7f0c4d23cb87b641aca6325044d87c6c2bf61707054387cfc17ea649323599625c15dd43bf8b1987934403e479737ef8291aeb7f5f3f2cdf82634a6be163328df566fe9d7e0b7f0b1987934a37f576f044d857ec2e0e0a8705239a4e29d7f0c4d335f91afc16ad66bf8f9491e4a8d7f0a51041683254e57e093d23cb5cafe1aca3381319287d6c11b6089b068d85c6c1b3615fb0b8382a1c130e1607066a82fd42d5a0a15331482f54ccde0960af9fc3134b80a0d6531928226c3e3615fb2c025ecfe9fbe0bdd299f87934c67d733f84ec941eaa67f433f319fc24f416fd433f8f91858ccea7e0b5704ec994faea7f1f290afa9537aca7f7fdf0bfc8319414ca16a50442831bc107a22a50f55826ac2f560933059985acc3f6617730b05822ac2f6616cb051582acc1aa2507b0f8887ffc109a08b104b887c84455e1f15050c85bd4a6f21ee90b9785a4411b21f7d045a500fedfbe52b8bfefd277c67026f00b7efc226cc6494fdf862687b64d1be479706b282994670208db066d85b6c2e36089b0b4d8321c2e0e0a470f139e77c16fe7ebb328088f3af3bf17d33fd35677e10020da10b385277e3eb60cdb0b6d8346c1136169b05e38291c3c4e5d00bb6fd0b7cadbf0a65336fcce04c64a16db044d85a6c148e23cf3f5d8789cca0142dfad5d8226c2bf6170705438291c840d54df9bdd96aec88d26b92bc6fc57d48f267256b46fd8d7c65d27a05044d857ec2e0e0a87052387cfc17ea178d05bf99d7e403e4938a3afc33542c420c150660824741b422caea9afd457c16fd635f86b28299467021f5b066d85b6c1a36089b0b4d82f1c148e1e2728af82dfce2bf201f2e805457e2f1a1f3eb0afc3154f4be665f05ab5797e3c7a6baeb72fc7a843bd216550b4e87bb2ccbf0d3d252f9c40af4bf09d904ba9b17c94bf0b8d0f9f5c97e11e6090b068c8d5fc1b821fb104b85b17e120a0d3d22ed9e204918e0d5532cf9531ab0bf1eab0bd5824cc2d660ab327e35817e2fa61e3d2a335fe7e120a0d3d2e37879ac12d60d6b0bb5824cc16661f330b598302c3fe6090b0b3993112873f599f0482834f4a9824d9fa2ed9aa2c1aaa659f8499899a43c667746accfc33c4f13e0d250b9287c947172727938148817417d617eb0ff58306c16a20933059987ccc2d6609b30bb985ecc1b5615f31fa298c9cd93f449f057882e242d22649f8f90825c2893f50ef06785e27ecede5e1f2f8f97dbce79e7f1ea84fd122cbff26bf93db75fc7e6f22736eaf8fc58cc3cc6531f04898344ccd320d9b0482834f4113675eb04c693dbaa63f6d1f0482834f4ebd65d1f85c68247ada3f1e63308f85d343e9a669906cd824141a7a089b3af582e1c131a16acb08fd307cfc3d411fa6ac82002fc3f76992bb75787ecc3e4fef069e9cdbcac3f0b8d04475987e100217ad0b7287b9413ca0c1f05af82504125e5c1f2fb787f7ab83f16333a0f9307e131a501eba0fd3dbc1136175b0543911b4cc52601f0491831442ce1501f869e9cdbac03f446d3314983d412460bc90b3853fbe120a3d63069e9e1e4ecde448506a882d44131a0b8d0f8887784dede091f2af7835942c66177f23e7557beb3de47cf0f3293bbc1b7d59ef8bd68798c2e9a1f4d066687cbc139e16ad04c39bef41b0d4eefa6e7826943f4a0a6519c098c9411b616db044d85c6c2d360a470be385aec3e4e1e272e8082cbc2f5a48ef048e82674428251cf17a4523be95c617acb877c57f43da550ef84849e6e4102140ef8afe827f42e455f6f8f1e90dbadedf0b8d0b5f53dbe19b6456ebbb7c2e34e6dd576fb1929e812cedf696f219351dbe2dea093ebdb7c7fac18361f330b599d1e2e6df3f3f3b3d985ec8ab5436f8fc69329afadf1633043182f1c2f8e0d1b044d87d6c8adf0b8731928de02b2df09052a7c5a5bea4de3f44a4b7c20042f5a0ae50b7282d7c2dbe5327062f5b9be2e360c46a737c2dd4aa49766faca39d9eca84d666f840087e8414c217b4ad37c374c17a61f2520e35c9be3ffe08aea937c7aac12661fb338375f1be1a7a7faeae37d04142cc56c6f9c5c9071cf08e0856aa37c20b42eea3340a237dde1c64dd786fb8818335ab0df0d051f775a1bee2060a56a437c34f418bd706f86a88e514192243b8a037dc40c2dad7faf8678878242c2e0b1732e45debe100217ad0f3182ff41b4217a13b2a5aebe3f1a4d12a5d7c5eb43cc616830f418293c13be1ded0ff695abc167e79af1ca7820b4e35d79af8b1985ffc3c7a1f8d2cc95c6be12ca0c6506d682e1c1a7a089b2cc985f1c3f1a789cab57dd2bcb55e792f05ec87abab55f096526578346c3f3609d106e887f24122209892e428236a995f088726425d2beb15e09650416836b465820a8cac57d02bc12360d1b0fcd83744122234d8a057de4bc1b4a1633172499cbc2bf6089b308159cbe1002632f06608b1cc18b6089b0ba382ff4eee9632f86088374414b60c9b0bc382734142a21390f5685ad415a9792f9f80964be11360a872642524be17ba093d0bd185ffac25f17ad048d82a6c605e0d1b0b4d827ec3c8e201f0f6a85b54182a09dd048e528beb3261f56b917c7e343dad522f867891f3c2fa21fd10604828243cee17770b0082c043be21eb73817980bca05e1696b817c58cc5681502f9c5f8e53ac05f097504b89f3242ee608f3049987ccc17660d6b2c2b51f3e92ae5bcebde7cdedc1b595bcfa1e794f3c3f1a73cf85c6836faa79f173f0bc6820fa879f1f230b199373c88c20a1ea6e7dd83c14ea69cf0f1f825d411ae28151ca75a73efd9e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3a17090a0e83474370570f94a0e863db216570682aef03bb43bea104548275c17ae0c0f05078243c191e0b8f0627bcc854b43e12104cb82764160ae9a14e90a66862f1a1f0ef4d0c3594c64a089b0b8382a1c6d7e0d0b0659857ac17ea1f0f0bc6968942d45bea186788598cd6fe86a1054285a141ace0d376b506da878d424796eb50c2c143db20ca53512b1a862f1a1e1ec350e2a8419ce0cb7056f8377c160a1ed96f908597b15430d057950e3284162e1777193785bac2bd61deb0499832cc2d661e33068582bcc3db25c450f5f6328771420b67059b82a7c3db2f8a0f250c200413420ba106ac9debbf143df21048f6e2863db2e0a106d38375c2fae1f8f0447b42842f1a4796e850c7ca5f8420d96f050fb485e6420bd10b53835dc176edf218bc69d6acdf5aab20d790c33c4fcea08f126d287dc36e4316f304f9824cc3e661e6b0b75836ac2d461ea304218d1ecabc61eecd590d0b4cfcea7eab06c07cc86e0ae0d6531928226c3e3615fb0b8382a1c148e75996e90c2fd560419d21fde0afd03da43e521044085a9c2c2ee1210653b16042f1a15e6f290ee4843ceef921270b614868f2ef9218bc682afb72431735609082f4542420a5105db85e34df5a42752729744862ee63a770479784863e525324d090e5f043d2dc121840085eb43cc6f4212b0291c94ea72089b0afd85c1c150e0a4706e3820b4192a0bf55be0822341b420cc10b108208419aa0cdd048e87a74a17209cd04c4831c43f92172304198334def81fc218bc69beb4e02ddc21bbfca7086105a6374f610c798c170e0a273de78ef03e8430d6506948ce04c64a1f5b0b6d8226c1a36169b0bad857ec2e0e0a8705238261c3c4e0bf548106c0862f5a0c952e62640862f5a1e635be0820b4192a4c850b5687b3416260d23059182474b3be3b4efbe0ddfe418e9b7c1841682fd4bee997c18b5382f5d0f82178d05db61f06bc0e4ca6fde0c7995b181bbc18fff85d943eca08e5047382b9c116e0ab706878207c12be175f066f8277c12021f010536835b553823381046d8336c2e36089b064385c1d33820c4d052f82fd42f1a4c85064a982a4cc5199c1842f87e353d01a9c1cb608217c4ffe16550f658272c1b9617cb049982ccc3e6616b305d985bcc18160db30ff985e2c18e60b4b06b582c2ceed196c1b48cb6b03cd83335f04ad85eec14f6170705439f313b583bf4104b283194189af8c1053a879d48556089b0b8382a1c3c5e0dd90667998ec2dd609eb0ef5a010412661f330b5985bcc14d60beb06b582bcdd482268b06e28d663f18354b90b7a9d093b183c5816bc0b1e04e55236bf053a8342c19660cf30af587dc42d4609b10b61820b462b1bf41c7a085a9c17ae0ab737d69c05c176d8f41d7c085d942dda08e70f80829b41ada9e814720b35053682804146a066d062cc617e305f585fac3fd60c1b049982ccc3e6616b30b758282c1096098b0af985a8c3d46389705f4894ab9a83f54168a0635068f321ea2faa0d1e643d4616eb04f5857ac3bd609330f99832cc2d6616f305a58342c15e6ea41065287dc412f20918e8a0c33c42cc617e305f58306c126616b30bb985bac2be61ea30fb8890647c918e418f2983135e48209c306e285a8c2dd61deb1acc824cc2d6616f30579ba90619e221690fb885e247c91f2418b3187dbdd082cc41183d8b85d008216a30f518354c1a72173906528914411e1cc418b31878bc3f8a08f53d00a01042d4616c306a9820b44f96315905b29035463dde84196008309c144e171b044d8321c2e0e80410b5185b0c189a6e52c020c5bac2bd6093306598302c1a1643f4d7c0fee056f020c81630087b9b6f03c7816bc0dbeb48f2e701747408feeb8f030b0f04ba9caa3f7030c550626b16048f2e0ca9149dbda041b4a2c010f7b8209c184e1e27068d85c6c2d361edb0bed85b6c6d7e0d0b0659857dc5e320cf30f1887dc4a88e09b13242826238b030cf106408238419c20d0105f89d6ac3ee216510fd9831cc12661f3306b98302c121609eb048c85a8c2ef22d9905f467a064ffe3eeef740c33c415e208913a3f63a0612ea5146fb40c7ffc11520ca905548269c13ae090f05478263c2f1e17010587b6204160a293b04328b004104e1e27068d85a6c3db616db06789caa46d7e1e7504858342c5e321f3306598f22c3c620c730679833243ee20989056482734da261650ec40c265c2bea0b05149d8b004aae215f6f840c598c3ffe0c5569008258dfa0208a9065482aa43d52090f05478263c2f1ea30104cbb0c0414ea35010685832cc2bd615f70fc882c1452763b3b1b2d85a8c2cca4cfd237a87fdc2d8609110b089d80cdde9a30184bab0c061a0a240b1b5f7f4063ffe8e010bb287d9411ca08e706878257c2ebe0cdf7280825d4b0dde50184008595cb0de0a750582b50043caa0bcb166c878bc19664cd30af5836942cca2c01237a85a8c144e09110b0885b0c1386089b0fb787c6cec060cc0c700c7ffdcc020c17053bbc804945de601e300b68034c0359930f2b71806ff5e0a7504ba9f80c194dda01d5009e7fcb32671fed500c33c412ea65ff59007c80612eab201ac2f9427ba4031663620087d9411ca0d6d4e00825d5d802167d156467006edfe22b6f600dc9a42cea1e55102c87b2cc7320a02ea00dd0f482da4a5722668942b88031663600085f8c17d609330b05879ad10020ca91a8062007200279ff04ba9bbfc1a059001b4ff825d4409e61fee000c59f43c8a75ff065485aa43c0217010b3682db46c960b990b3a8322c15160933059982b2c19d61eeb044a8f13c2f063588baffc33c4b3fe65ff8be887f44e6b579ffacc985a5ab3ff61ff34ffd664c194e71ff86ab82c14e0c961ff84ba9febcbbf25e7b06815bbfe2cc6167d10a75dbfe2cc61ecb121c8372a8dff7faf0f1e8325ab5ff3f45194887eca95ff0d3d050f5cbfe17d617eb0ff5824cc16661f330b058282c1b560d19048c9b97c17d178ff84ec89242b1ff0b8d06ab5a3fe1a7a0d3ea47fc33c41162097105d885ec41212) (ReplayFast.packedGroup 6 0xb050fc687b65206225e566e8972a458020827068d87e6ce5520a753964857db20639d2104cb780c62cc66b7f77e88278c162e1777058287e34d599efd18b31aef442c2e1e770436879b416c608e3058287e3587a254ad04ec8235b77a30b050fc6b0f45a7a209d904baa97447e7e2367302f74f462d2e0ca7062b87b65b9a1c3d185289797b07a308f10fb887cc44929ddd186be879633ba34baf0b6b7b74614a27102d6e8c7e34fe51cdd1f84087bdb1ba30cf10be887f4496b61696cae8fc204199de5d18fc69c9a34ba346ff0f73717463e521ed77ce8c5dd4873db9d18fbe8580bb3a31fff70e887d5c12ea090548e862746893e0af105c49927cdc4d91d1e0e89651bc3a30a512cc9b07463ffed6d0c0e8c359414ca1fff7368858fd1da21f576b689664b1da309750fff9cdbdada30b8d065f65b46184688d0f368c7ca4c64a3381044d87d6c2db61707054385f1c1a36169b04c38789d85a21e63041685ab43d9a5af6e168eb345b9a209575fd0820fbb9a3ecd139179c7fbd9a31f8d47406b3462e7e1ed704ba9787be9a30c557c08b53463ffef0d1426885bfb49a32845100f713463ffeb8d0c268c7ffc127ab8d1ef90832fbb1a30c71059687a33d1a316f315b7827cb91a3ee8106c0623461a5a70eef868c7c8d7ea268b90482a034414ca1ed97ba8603463db2a2914d286fd46104e0a27068d8226c13f61f1b05239f5d3eea309050fffa6944110a1f05053785bbdf2a238ff49a8b6d46f08e38b8cda8c5cc41a620d810484827a4138a22d30f1c8329326a31fff30529fcccae061e0b04858342c16661f33065985e2c16960cf3065582134116209710bd882ec41b02b1e11a207e546454a083d0f55826ac1b5617ab049982ccc3e6616b30bb98582c1296084b04f987fac156638b94b28825c42f620bb111578d105eca30a195b28c311412f20ca4cb28c33c42e620d3106c08242413d22f43049c8286334a3612f295c8226c18b60cdb047d8289c164ef4110fffac64508a21f570fffa71447a9608aece28c7ffcc7c5ec518bd682474108e1647068d8326c2cb60c3b043d87eec1472d390c228c20042cc61e630fffb70449cde7d750b9e8211c188e1647068d85c6c1936165b061d821ec178e0c870fdd87c1c192a0ad5050a82fd4198217216ac885b0c1b460923061185bbc14720b131c7f9e11c2e2617e306e2a0e4414de1f4569c8c2ee41b7216b10574835245a218391b0529fccc1b02160b04858a7fc12661f3305d882ecc18e66ceaeac8c798c3ffe0863044685a341a5a09b1053882c4c2dde1f4324d1829bcfe66346504b86c64619e21fff069285c947172205d05f585fac3fd6081b049982ccc3e660cb304d985dcc2c160c8b0bd985ccc1b56088b1abf822bc2e320919068c85bbc4c3e0a6f171c87d5de8c25a6f3b2587ff52e21a291867887ffc1aca1fa5053287994c25e52b9044d8336c19761e07051382c9cca061f570482bd045e8c29b11069285c9471725a6f102e82fac2fd61feb040d87ff412660b330f99832cc136617730b058322c2f66173306d58222c12320d193b2585c652e23097106e0836043bd208a10f768594473aa3264cd88f70449cde7d750b9e8211c188e1647068d85c6c19360c3b043d82f1c190e1fbb0f838200417ea0c95056a828541982951105388e6db2a2316630f3187ffc2dde0a393c23b784410c6088d069685f24162609890b8985e4c3e860d890b2485f8c14de16e93323879641b9dde118b318798c3ffe16c306d18308c162617130bf18371514220c8d0be4826241b121e4905248b44417720dcf3323829bb14231fff04d882f242e1a29ff04c4999bcfe661e490bea8b51414dddc1184fd877ec1a360c9b042387f1ce2bdf41185ee939bda82309fb0efd8346c193608470fe397403f02380116408b40442c66f1610532900fb90230b67059b8207c3db28fe0e808c7b6512c20af70bef8325d1fc18011850782a3d3fc2896104a767f862c66f1612bb782994d4ad8fe1b5bf8798c120aed610f4483214130a1785054f8367c2e12abe10b19af583d7c30803393c6af877ac2b6e150f0bf784403e084706238346c2e3609870b03b1d83fbc355253701857ebbbc30cf1044287c142f5e176f04589829471fe7f330f058242c1a160b330f99832cc2f160b4b4cf0c33cc12e217b105d8836041212b1e18b3483114194a16790f9c6878612360a9b068d85a6c13f61e47100f87b54142a5a04e770c7b542daa0c1515376db8614ca1e65309794ae411360cbb0f0382e1d89c20bdd1152820f43d560dab049987ccc2ee60b8b04f9939bc13f61dfb068d8326c108e1fc705318318c1b06091f0bd68588c1246091d0bb78230c91fe17aee270c5eb58ec27d75100f827ec3bf60d1b064d8356c160e08870fe38298c18c60d83048f82fd4192a162333148248c123a16710bce8317411861721052c85ebc58de08cf045892c938ec3084706238591c1a36171b064d827ec16b60c870f8382fd4b12e0c950416998a42ce20ad50b5682f54ccddbd618fcf85f4c127abea0f6b0fb98552c20a6531928226c3e3615fb0b8382a1c148e17c7110f9d66417bae9610bbfb7483d2c317d34fd06a587e2c29e6144b0c5f4d6cc1f1618f3193bec2e9a0bad04c382e1c1a36089b048d8211c2bf67d74cf30c5dfca4adee6184e9835942c66b6610bbf9c95b6cc3093d4fd0759862f5a1e630fff82af4177a17bd04898344c3c2e09770bc78327c19be087f04ff823fc3db2bc6119c08236c2e361607064a89ce378c3c4615a3085afc120a8c610be9b7c8318c36af50eff7d1863cea6326da30c274c2c661dff0582b7c842d7dc46185eeae1842c66dfa0dc30c2004d572089b0f8d857ec3daa16d5050a9266360c31e752cb7741862f1a3e370f55824cc2ee608f10f9897dab7f4317d37e1077e86127a1dfecfd0eee84129a17e70fdb82a3c1a3e095f063f825fd8f41e7a18f56835942d59c7a18f6c83415be4208beddd0f76842eca16ed055b8343c2fde081f0f2f8237c3dbe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x958906d482ea42f520da706eb87e3c10821e410bbab692374930d3d253d7692686b6089b06cd85d6c14f615fb712485c3c1a7a561f23cb789275562090546248e2e43fd61f3306d588a94f08e1df734398203b1893aab149c48294560c20961622482f74565dc449a9bc91c94a6aa0d870b8d8276c19e2aab10efbb562413120d8967c49a1cc101e38ff6af8b8e2412120bb104b8878c4c88e42470bfb73e263d5609ab0bd5824cc166616b304d987ecc2ee6160b0bd982acc12320d193b25825c43c620dc13223909fc10d217f6c9c4e76241b2de3898bb9833cc12660cb30f19904537b130a230612877e33b131df70fc89becc3f8a0a250b3892654a6a9d58985128d1db2b13fc097784829d486b6089b0f8d8366c1276097b0afd8291c2f8eda8948c487b9cbd520ca6c8c4e8624403edb08d0c4c7adc3c7e09570482a1a25556208031c5c82fac3fd609330f998582c2e660dab06979f83c3f224fd2c344f09c47a6e92094b5876a2614a21e7551f887b9c3d6e1e3f29aa8261c1a360827048299a652412479721e7af22619e2aab1069285c94100638b9102e82fac2fd61feb049982ccc3e6609b30bb98582c2f66173306d5824641a32bf093b25825c41b820d810450877a42ca21eed05c4829a484fdbf098678b7c262fa21fd104b87bc2764128bf17f0473c27556209051eb1825c41aa21773049982ecc3d5622a5715885a43761317b11dab76c2686b63d237584c226c148ee308e584c5bd444be335f21ad8807c1136e3098be39faedfbe223cec184c33c555623d6305a88354494f241791c5ca6424454a1eab06d5824cc3e6609b30bb9827cc893e358105c49ace332130cf1555895414d3ae68570b058782c1a1609330599832cc1b660cf344e87f82755621ee70f5b878fc12ae09051eb1929e482f238b90bba94d5486b6225f04c38226c1a360d9b0be38209ccd32a20923e791e5b141317ad2a458798b64135ea951389534b24130a470be3a882617ba5d00e104eaac43e4a5264fe04c31550012c8093e37a30241b6e0b8d4ff86302730120d3d23cb85dd486b6089b06cd85c1c150e669905fa9600de0119809cff885dd59fe2394ee404c585c1a7a577ef804eaac4120a4dcf06e982f4cd8dda009868c912dce5fd8009853a825d5afe2eff14ff8c34f48f2deff1fbf8963fd9fe30b8d266982cbbefe30b8d1ca78355bafe316170653834f49c62edd0e3f8c359c2c1e1fef45f88287c3c3e0b8d257f91e5b97e316f5278062fc611ea435b1e91b4fc611360a470be3a8fc6fd7623cf100fbf7c62f5a5d010b118209c123a0d1b042e8261c19aa0b0d06d6757c612960b4b049987ccc3c666cb2c2f8f7ec5f0e289f106b38303c2fde179f049eada8313e385710bef8253c192e0af70fef857fc17fe1ed9677887b5d48e29ef18b9f8de44e79e4796e778c2945ade217753b4c90d6bade39b71053a90aaceff222bf29aa8226c44be0d8706cd85eec14f615fb0b8382a1c1b8e09050b8d8276daee209af040085eb4105a0c956878820bc1b7e0bf506468223413620da104b082b0418421621051098b9419aa0971066e822c4123a0d6f04ce85ee43df20a38e878c2fd4100217ad0646822341b420961061085884a88e0cd504c4833743f920c7138fa85c8baee3080105ee82fd4105a0c950646833541b42162104b066dc6120aaab11eb185bd486b6089b253c835442e0e0a8706e3820bc135e1f113bfc94d54130e1f87068d85a6c104e0afb05fa820b4192a088d2023903bc18e985718be9a45c4130209d7048782e3c189e92b10587823d55562093d52d0645c7fce20ced4958b51c41a7d8171d558911bbfce3ee710fb68585c127a8520f738ed1c50d628c715638ac9c410be1e3d553887b655562ea710b2b87e352ba20d11373e878bbd4e309754a386a9c614ea09f50b2b8276528e1b271c9588de443db282715138c27d584e34cd30697609c755620957334c912141b360a752af56b1c6150292b10f73631c63d0292b10f5b6d1c618aad4718b7aa258328e3aab10536952e348e315f522348a12486b5f87184548369c1bae160f068787e3c2c9e0d4f495885c3c3db2093d40388365c2bea8960c038eaac4890a0a7544b077ec62f5aa7b1068785fb4183a0d4f495885c3c17fa727b273990d6b4f63fdb104c08275c181e090f05c78313c129e92b10be982c3c8d72aab141d88265c13b20b054cd0a3d03076315f5382b7f6c7b56286b168d8be6c42fde08df0f6f8595c2fbe085f0be9878f43db21f8d55589f44d2ba1f9b1f8d885f4d25621ee704ab87b641a0a379169587c6c6729e1ed6d8d8c29d4b8d9d1b1d5588294413b2aeb10bef8325c15ee15ff0bcf85cfc12eaf9d0d758c5f4c160ae6b1495887b9c6f2296b1a91791e5bcd631edf13ffb974410bd86b18bb28317d25621fdeed58c315492de7256f558c5bd5f021aab18bdb8323ce6fd8ab184c0a72c4161db2b1c958a72c3a563522f36b964ac618aaca30f158c5dccc292d120e158c2e342cbd82b184ec9a5bcc64dbcb186b88f4951ba19cb18fff822a419520aa90f548269c174e09d705eb8283c121e0a8f04c782e3c2f1e0c4f0527878042cda094f0b19834f5a161b0b184588250ba1631ed95f9887c9471720beb04998582c6d7dbf31c898b6cc5366209051b5f8242c3e660c7305a5835ac6bca097505a8835448af21ef706ec857dbb66317f93b9466cc7426209974998829d4120ad5312e369334c2bed933184828dafc2c161e0b068582c2c12660b33065985acc11960cf30be582bd52a62d53184c69f6b32a63435b044d85c1c150e813106aa825545e321f71048a8205413620b3105fa8da6c4b6e1ff6c898c7ca4132ea13184babf8c502630b8d0f877f8c619e20905048c8bc642c161e0b04858342c12660b330f99832cc2de60db3063982d2c1ad60cf33c7f82d448af20b89224f728c63ffe1f230be9878f5c0620ca9055482e9c13ae0bd706078283c191e0a8f04c782e3c2f1e0c4f0527a90c43e52099704baab7434863) (ReplayFast.packedGroup 6 0x8f190b6188f3cd5c6f118c78ceaac4e2ae0d81367582ec440dde71984fd877ec1a360c9b04238209c3f8e0c6345048298b56331fff3c23b57c471fe726f62d487e957e520a6f5e8ca0c6613f628996e086f467aa32911906138289c2e36089b0b5d8291c403ea068ea8cc8f3c11361ebb788c85d54403e0c470b2385c6c19360b5b064387c1d8c5243e2f88cc318d40d2374f05e3644661002ee19066085885ff52175506d1b94a41a36be28f70cc20043cc60b810bd082e841342bc19590c87d54403e0b3d06d1b94a4188e0d1b0b8d8249c2d7608d90afebb1441625b2198bd68798c2c460c23048e82c4c108e1f43165f6f066182aa928ee0ceaac5c8320c01063485f841a322ced0b058242c138a8a28f20ceaac47ada2f950f12827141b8a2354ec0cc7ffc18f2a2e96e08a39a411360b3b065d87aec100e1e87066382c9c114e726f5ef4829bd67d20dcf0422821a41a32160b0f05824cc1666170b0f4582a2c2f1608eb0b8c8e25c496e3e7d3b3087ce414fa17f504a16cfa61002b9e906608248d47d3cae93d018807cdcde1e7adef4c20043cc6f1e95cf4833042f420ba104d0823642bfa0b130fa182df42ca61e490491a44a373d308010f318208414421e5905bea27a72da20b12f8f4c20043cc61f194d74833042c420c210410828856dd2a06965748211c14460d1b058987d0d7c51b6e98baa85cf5ca520d1b043daf8a4ba5a2311059a879242f999ae9840082e8413420d58e574c200418c60bc7068d859ecf406ffa9066068ba6104e0c2705138346c2e36089b04fd85aec148e201f50349c9bbe9d31fff62d4831e5bf520a6f6c64b55a41b4a0865345c830cc104e0c2705138346c2e36089b0f9d827ec128e1e7b0bdd8291c1872201f3937a2da41b9e08450434834642c161e0b049982ccc2e161e8b054585e2c11d617191c4b892dc7cfa1f39045c829f561618b69840085eb57ad27df53d0187fa41982091d041082885bba1bd6984008268c648a0c1506be8335414ba17a1047483303aad3c56905138226c124623cee2b4c798c3ffedc1147348226c19b60b3b065d823eddcd21ec5055287f14184a08250652822641626098904228373c16fa2072f734c7ffc16caf6690457639a6148edf48fb34c20043cc6179b066d87f6c16761ebb05bd823ec100e08a74e3482314158a0b490fa487c6416260a232fb9857f417421f590f6983304136a16210f1a671a610021e6304c483145b0d21f55100f8311c2e361e3b264185b1418a60a5325bf82cd3b0d31e6350348211c188e0d1b0b8d82f1c3c760a6326418214c2d89a0698400bfea52d520cc0ffd4c20042c425798efd4c798d375265f9044d8336c144e08a75dd482a942e8a1f4504c482c4c1446172d68946eea63ffea6293f2b66ea610020da504329a2e41866082706138289c1a36171b044d827ec3cf60a47100fa36a42f427a03066a8305464898da9840085eb41982be290b108230c4ab20cd4e2d4c20043ffe16ef3c23b57c471fe726f5f94829bd35520da504329a2e4104e0c2705138346c2e36089b04cd821ec13f616bb0bdd8291c1472201f7354825852d530ba1435479aa610020c210510826e30d5308010bd685e8413425cf8cd54c5eb525520a27044d8291c479e7ebb04618e5fb2553c2a9044d8291d9391c2a98f3187ffd55620cdb059d87aec11f60b27785487b14154a1625051282c4c13121f4305e6836245a223fb506e7827a42bd22f9524d685f8459d9f0a98f3182d942e8a0b450fa2826243e320b1306288acdb7e53aab130529fccc2c161e0b04858342c12660b330f99832cc2e160db30545831cc19e617193423adb2412e20bb10bd8a18a31653091b0f8d82a6c1a36089b0b4d82f1c144e1e47345c9c57b7a531fff0f8285bbc71fef928d694c7c14110a6e56c694da2e4a571f529d558bd3436a531fff5558b67442c7de52984238209c403edc11066a7e4a63ffeaab10442a4d4414dde9298bec9280b5253173d066a724a63ffeaab10b7f85f4d09a1d129eb1487b4b2253ee293d01af8a41a361f5b0443aa7237c53099b043d9ab6c12c1ee298f3d835ec2e36169b046d85a1d5391d6298fff857f4115de6298fffa98a63f8a08aee314c2f24b3bd8629d558878cc1ae61eab37138360418e61f33392f628a61266b1c8f914ff0a411ea82290b1995b7d1191a2299e91b4fc4b5758229c4b082ffbf8538309053aa80a42c662c0104198309c144e1e270b8d8226c2d36160706438271c2e0e16db0bd6951bc105a0c9504e682fd413120c8d264287f2418e253b5063a680a610021e6363e48ce041a5263250fad85b6c11360d1b0b4d85d6c2e0e0a8704c38789d6992eab0e3e4d0aac6f76089b0afd85c1c150e0a4705fa820042f5a1e63755891c94eff20c9529aa998a4990a098706c3836841a36171b06608209c3ff6162104108335419ba091d0f4e82cd43d9a09cd05898262419a61fc922236a727b1a20988e4e4c2214fd768a0911e76c7263e660c7337136472619e2aab10bb98582c129609713f9982ec42f62083d11578b5f41432b65104846db2619e2aab1069885cc591a20908e364c35dc3f1e0adf3b6f6eb2610020c210f5866b262cc6aab10b5e87af415be086d0f36857fc2fa692b1049e8280c3c7e75570f35835ac2deab8a1049987ccc131a1e3329296d32617ea082d064a93214191a16ad06d0859c43d9a2b4eec64c252c169609330f99878cc9c0188c98b31833b42dc60c6d06b196be417fe39ef0be9a05c414eabba0efa4dfaec7fde23cef7a4c5eb43cc6091b054d8c0bc1a36169b0f118288c178e1e47048e8fcbc1625bb49d55890e7bb693a5496ca485d943eca08e50473822dc1a1e17ef046f824043e020a6d06b6bf5263db28d490b2b97aa413ea1e2f266998c4b1a930a516584aaac410be27ff069e9eba34a93aab104548303c121e8bf14558765263db208010bd6b1fc55c920ae50b728339d029247970bbab0ac490066e8ac0a4c2f742eea435b044d857ec19aa486ed724c20042f5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x941062fa2be43cae56010f948798c92de5a93044d857ec150e1747066a9851c3e4616332aba9d9a4e4520b130f6682eb4130e0d87068d85c6c3eb61ffb04c4878d4145a0cd1044682e8d3bb18af9852885dd4dd16668b417c64be62fa68778f17cc798c2e9a1f4d73d060be61aca6324fe7ce6b643f3dbcf98bff87f7c3bfeff78f67cc24f46f2217ff0fef877fc189aff78ea7cc5ffc3fbe1dff0b9f831356ef184f9d55885cfda1f238b90ff587ccc1b563f4576e887b5c12ea7826e87ce83e43dae0d3d2689683e7556209751bc89d9bbfef3aab15bbc87ca43dae09d97bbc85cfc12eac5d0fbbcc3155bbb1b779cf78831543db278df0482bf0a43dad8779d5588274c1a4a17250f928e2e440ba0beb0ff5824cc3e66160b0f6585ccc1b56f1790eff85ffc3fbee5795abc87ca4454a5a5742f88d5fcbcadb5798f6b99ae4d0ad9579dbdcba1e3caf30a757cbc87ca584f21ed6fcbcfa5e43dae09756eec85cfbd2f35a5758d89554c99a609aef8bcc5eb43cc6867906de82ef43f7a22a57f3c605e6d5ea093eff3ccd5fc72de0d19048c82abc13de166f0fd487ba4d8fe1fc50be783764168a29c1052c619e62f5a1e63413c85a0c130622a51abf8e5bc12321eaf0ef79ae843dd27df537e49e27384f322a57c3c609e6454ad0791abf8e5bc1a32091935d09b1fdb0f2f87912ca8255c3cae08570fcba77645de665f8fc3ceaac5a8b25a6eec3cc7ca4632adb48f43cc33c555626327393c82d44d93e0d50e83ceaac4ceeab2b91cb78d5fc1a32091905c6825d4d7426c7f12cab6d243e520d56fbdcc57d4655db7b98678aaac5d7c20b5106a89127c17123581269c6eee6100217ad0fff826a41b520ba90bd485e9c2fae1e0f0f478363c109e1e4f0420879053372098d42dc824156b720d4f4958831342e1db5b9d558879342e1eedd133ba9d7ac1b2d85b9849e834f41a9e1e4d0b87666e619e2aab1795c824f4454a083d06a787aac13560dab0bd5824cc16661f330b5985dcc2c160b8b0425827cc1566ba494f9c85fe43e0a0885040785fdd2ca2097105d885ec4121222af0622828643cf21f38f95cc5dd5c571b2b9d558824646afea008f15ceaac53e7217f90632829942cca16a505d2b3ce43e0a0885040785fdd0872db510efb94de416b21f7d5c5cbe8e41b2db8b9d5589fcccf08ed5f10b058782c12160933059987ccc2e160a8b06b585c6414066847043e9bf4413ed9f39d79c858cd9e71af39db9cb3ce61a9e92b144b085c3b6e731f23439c82b6413b2db490f948365b0e738b390b878241596720d970f948fb55b491cb3984baa0c2316731e632bb78226c1b360a7b04bd857ec2f8e993904d28799467021f5b046d85b6c1a36171b0b4d8261c2d761e270efb83564bee60b590589836d43d9ae7a0cc9cf69243d4a17a5589c877dc17b20960d89cc5cd4a6aa098706c38346c2e360827069382414b2161df705ec8365d8872bc896d1c8acbc17ba0da30efc8203d0872dc197d1cde11dabe2bf28ed1cc798c14c60db905ee85fdc108a08693bdcba345b1920d195f948582c3c16080f049982ccd7b12170b054582c4c496e1ecd1d6b6d0e612ea78ff2d7f9febbc8730c5504baaed23887309054184610e613e646011c7f6e0e62ff20a650f828221416de0baf4dec858f4107a22a50f55826ac1b5617ab049982ccc3e6616b30fd985dcc171608ab0425827cc1566e7d92a6f8315bcfb3733f0fffaaac4109a35cf04589c55c5b5d9bd98fff91e5cfe6660a50f058342c16660cb30bc5833cc1956084d0458825c576121f38eeecc2415e4519dd999c0b6d23dbb308010fffa6b642dc21ee10af082a24142e17810520858cc11eaf9d9d8ec8807c108e0d1b04cd87e6c12c21f29313e87b4363b31e637d6cb3b64108e0a47068d8226c2ff60bc705138318c1846a6d9058973b6738420c9504168581d1ab2171b0613994034db31e630fc985e4c1a69fad9bf5daeb6611361e074e1066b663cc61fff5c6c858cc18661fd304c787c7c2ebe0b1304138309c144e0d1b0b8d8226c13f60c870f8d85c1c148e4469100f87d5d06120a75040085eb417ea0c9523af6e3663cc6fa5958ac82614170a1785058485c24182608f572ac87994105a0c9573ac8807c188e16470b8d8326c16b60c870f8382fd4990a66290491b18a3ceb38d590491a75641a36165b061d87cec10f609fb04c385b1c178e411f5e0c83355cf420a63056182854186a0a3504dc8596415d19d5986ad82c1c110e59df260d6356618c60bc7068d82c1c110e3f84f2acdc994130e0d1b04238807ce4ca098705c38346c11360b070443857ecd271b159847a99b7c7a46d3f121556856614321e0b059985e2c11eaee59112f92ea3dcb33381319285b6c1136169b052388f3cfd761e2706c1a2824b0018659853a9db7bf4b31fff55588263c3e3e175f4a2c834942e4a38b9102e82fac3fd609330f998582c2e660dab0fffaaac5165222a522348346412321f5732c3b5167e8c2bc88ca2cc7ffd165244690fab82dd510b21ea504d2bd3a5cc5216ef418cb566310b3e69941ccb7e6413f61dfb068d8326c108e08270fe38807c9525df99ce4c87d542eaa201f0b9eb94a4188e0a47068d85c6c113617fb0fa382f1c3e4e0a270491820043ffea3e9043183304104208af0f318376446220b350fc9a27a307331fff0b77a0c65ab3278476af88e3fce4de0dd95f94b70641b9dd5998400aaac417ba22a57ca887aac13560dab05d585eac12660b330f99832cc2d661fb30bd98212c13e60d8b055987f651e3216c3063182f1c1a360b070443bfea4198217a106d090f8b2d33aab1583079a6616ea1fff764ca6a6488d21f57554ca0c2335331f1b1cbcbbd235533829905eea726413f61dfb068d8326c108e08270fe392a4b0533aab12f03bd3a43f4ad818ce4cc248d95d1ec998fff85bbd165244690fab87ffd5562ab1905ee88a95f2a21eab04d5836ac175617ab0537824cc16661f33065985acc3f6617b30425827cc1b160ab30fecb9c64115e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbda5062f824fc2c3e0a3f0b8787b9dfb4a09d904ab87ca5234a4796fed2e46951d09bda5c958bb745934abea534378365c194e786f0bab85dd5234a4797417c8226c1b361ed95558a1de4120a66992f3ea0743934b09d904ba9febd634baab132139d9bb234b098d7f528287d25620a4d0bcf7fa963db2dea4df52e980418bddea5d558b6a943d6e1e3f0f738feec149a84f90be982c14eb56b72137d6abc830d4baab104829781d0611daa5c958aca942c2ef2a50528825d4e68df2a5acc98235b654b0cf176e8a0a95394a0ce15a1c8329b054b0cf1555885f443fa2bcb0ce52c293509f1eca5840087ffc168217410fb085b843dc215e1054487a9c2ece0a17048b87c5c112e17810520b4295614a92b1052682a5b614b0c4d04f3742963db2b325053ab7c9412ea0aa72cc982e343bcddf258678aaac413ce8fc5569287c8c2c66f3254592bb7643e0a088504b38599dabe27847421c982947172ab25f1fc968a536a18b258bfc9cfe3e64b0a657cec6cc97b24a09e74d1285bd55562f9257692858cc8dea0a97224282a9bda4bb5255692c2a5c2fa60d057c428779b6a4b1f23621c82a9c120aedd906329b9f418cdf9258f94b10e4154dd925d558824149efe1de6d492c5a5d408a66bec492fe214176df1258f26a1613624be3f90458826fb224b6f750b6b784963f8a41570feb704963c9aae250b448345c112e9a2538d4bb7635c4b86255312a4be31c4bedd94d127d8963ffe08ff057f85efdb04a163ed312c29fc1afe8584c312c7ffc3e3e169f05cfb8513344b17ad0f3187ffdb04a0b030b4187a0c3c261717044b87ddc19ee0a4f04cf8277c3dfe0aff42128276411ea94250bff83414127aa424ca12c58cdc84b592f27b7690975562bfa104df610962dae15f50f9492ebbb04b1fff05babc0942ece17377c0885c7be04b16630fffa3f1419da0aed0b7182c5c3e2e1777047b8367c19fe1ed9392b87ca55f098fc58fffb9f14122e0d777c0887dfbcf8b1fff5558ba31413a617d3069285c943e4a08a51c5c8817417d61feb049987ccc2ee6160b0f6585ccc1b56adc505b387d9c3e6ee1450f8f6b717898ac2c55b62a571419520aa9050c65717638a89c51152ba715b38a0a97057baf3e3b38b0cf16f84aa713d38b1f617c086a7170cf271a93d7c6271615ce61570bef6c71614ca1f2960e282b9ccdbe17dee0e2ebb14a572089b417c87d843d4ec27905536bb16152e0c97057bb95e56af1b6c585e885a9c17ae0ab70b7baeb143e52c2790f4b6eb16454aad2915468d5fc186e0d19048c8e5bc126e6c7f0b1b87f15458b22f30feb70b163cca0c654a62ad31417a216a7055b88a94186ef87905ec87a5b698bf8113d7c82a5b298b0ba705eb9d95c129dc4c58fff8305c142e0a770b3b8263d1889e8c5ef2287b6410021fff45a2835043ec216e10f708578415121ea705d382b9c142ecf45053285995b841cf458482a1d142da20aa775a2ae1141aca0a975d6c94ae30e8baab16ac282a5c127adf210ef37ad17708a0a970b199ebe3168b1fff40a2a8d1414ee167704c7b3113468b08017c08828c42c62088952a2829942cca85457610a93442f5aec21044d857ec148ecee0d2a2fe5142c668545db3085bdbf28bd9450f91a2583b28b16f7295c8226c144ef585064a8807ccc520c470b8d8321bc28b0b3705078207d0b0981458fff85a9df0220c16ef22c7ffc15b21e6504b283195f48a0c81054087d842d4e0b67060bbc914c2ae0c96fd22c7ffd448a1f09044482f5c156e16777122bc9163e460d05049eaaac5e541e245bd7c85bdb448b1fff5222a7114174e0a0f382b8263b388b1fff7a228285d988b1f1f4622c5d7d4709f4458400be0443dc215e10544b7083488b1fff0f5382cdce4ae0a76dc22eaac4160ac8450ef3b4185f841c8458fffaaac50b0a1f1f6a68741163ffe171f0afa8315b408b15f50553a0116132e1657065385a5c15ae08d742c26be17bbb20ad6e7c2eaac41a4a17250f928e2e440ba0beb0bf587fac18360933059987ccc2d6609b30bb985ecc2e6615f34abc6ce163ffe17f90f6ca0c2474dda3858fffa76151b0a17d30b7faaac5e1a19d858fffaaac41a0af0d10b7f636175562d4d0fac2c3255a82216d4eac2c7e6c18b60d1b044d8209d1a5185858f31a3a14119a0a3f54c2823d51fc1a9858b7ab8be4130e0b87068d8226c123608870423857ec88d217570482a0c243ceabc8933afad9842efd8e85d0428587db10a0a7547f0af5843e4609050678aaac5e90aedd90f82822142ede17af421cb3214454a083d0f55826ac2f560933059985acc2ee6160b04a58212c15669a04e642eaac5bbc2091efa42eaac42fa638b9040187e7df9f278470f8285dbbf10baab1049eb7c83b10be8850f91b51c3d10b1f9f0b198241506120a570f94857d51fc25e0322346821725f217755558ac014120aa9050528a5a65d60a0d6505328ce0505f216db044d85a6c1b360a470be38789ccd3281d151048de43d60baab13d028226c1b360a470be399a652d6237911152858cc3d5609ab06d585eaca6aa0933059987ccc2d6609870b058212c13e60ab3068d8209d44121f050442823bc10de965148e46a41619e2aab104ab87ca5640a093d1bc888a94107a16330f55826ac1b5617ab049982ccc3e6616b30bb98582c1296084b04f982acc8e9ad9490f828221411de086f4d02e5945d40b097105d885ec4121222af7b286c8175562479723a6a081579f2df21041f6081619e2aab10f91858cdb2921f050442823bc10de84396af89fcccc14a160b71fc824cc1a621e710b9887e2c12120d8104e2827a4194a1e390fbc6c016120addd97a94b37e43e46edd90f828221419e216635558b848410ae1f97421c8355c1162e3f91152820f43d560dab049987ccc2ee60b8b04a587fac12e248ff05d88790c121217e3062295bc3c7f30cf15558b57c4fe6660a50f058342c16660cb30bc5a67839bf3aab15e7c824f5e541b5f9840085eb43ffe0ae50b7287b9413ca0c1f05af87d7c1882) (ReplayFast.packedGroup 6 0xb37065b87edc3eeee5150f5b6ef563ffee3d505e887edc14ee097769ea87adc2beab2d4e9eae4ac4120ab354f1eac20043ffe9ed50fa082224191216a705eb859dc16ee0cf70f94b975418aaedd105c682edbcbab0cf15558826dc2beae1d50b7b8793543aa17f90f8282214126e1637305290fadabe2ab24f0eac2c15e6a9a1d58482bcd542dee163325d49a994108d9ed58f3187ffdadaa0913047f8241415ea9cd4eb6ac7ffde5aa17e7054782d7c2f7e0d7f556a83155dba2ead585c6822fb55ab0a3f7892a6c550dc9f2d5e96aacb56120a9cd4e96ac29d4ff5e82d50bba87bd56a5182d58fff8263d202a15f505876735729aab8d504eb8283c2f1e901546aa87c8d362994d5844082d9c3c2e8d550f91a4ac53629b8d5e46a832dc183e16df79aaa355391ab1fff5faa82635802a59935e4abcd54166e0a7704bb87ddd5c29bf558fffa5d54166e0a7704bb87dddc32a92b15e4aaa495344997558bd68798c3ffef35559aab0054177a17bd047f877fc3e52163337b7a05e3e6ab1f234e4a6cd570d2ae19561aa822a41b4eac14e1aac7ffd1aaa0b6705078207c3e3e0b9f600a9747da3298d558fffa655415fe0c1704c785d7c3ebeb5290b7fb005418aa098d720a665563e52e1550bb28243c17be1fdf600a858cc131a4802f0aae69542e2e0a4f04ef85ffd802a163304c6a7745ecaa0b3f05c6826fbecab4469048d8346c178e27b70f82822143bde096f305290fad62499a55d92a832041502c0155b4abc9569c621ee6d92af5e543eca08e50b76824043e020a6d06b685f7c2c66cc5504c687934b559cc55fa2aab85410bdf455862a96a4cea725f3129aa8ec2c1136098706c385f1c1a36171b04ed8231c407aaab10f2a87b2c17960933065985bcc19e61f7129d4826c5fa921ea50bd285f6494063b8933f682444a039d795d558b6655156291a55e7c858cd2d625a932f9894de41136095b054382004a6aa3b0b3bfc8261c1b0e0d1b0b8d834ec158e09db7cca831942d4a0ba50442909b5759208990416b9284ddea08210f6885e446291f995d72487a95d251d995d55883155a32a0ca9055487aa4129e7729410a74657b5ca098d600a786563ffe16810f408375c166e0cb7053b87ddc15eec0150f94858cc131ad694db4ac31555c29d695ba9c8897c9aea1eb705c6836db0d2b1fff053a9febdd52a0af5053b7aa57952a08a9560a72a5615ea1fff057f8263c2ebe1f5f5a9485bfd802a0c5559c2a9053792b1f234638a72563ffec0950bb282adc103e095f0baf8337c13bea095052887ca5c12a0c55057a87e35556220154ae8b50041a22d095166c91bd3a12b1e2f100a9334bc12be515042f68257782a1656e04ae4ac57e2980958b5b85b7d3629bf15c4928598d5562e71537d69d6ac935242d3380991dd4c92665e2f38ac7ffc131afb15047fa6c53f62bf88504df85afdb5c99b158582acc542fce0a8f063fbe214117db3158fffaf45411da1617054f87bfd35921f7efe8ae81155c29bd158fffaaac54a2a0a0f04878263c149e0b0f049e823d4189a8814f28ac57d55c29a5158fffbe454182ec928fc8ac5eb43cc6093d508ab4b94131adae50f0e85a0c3d060b3f4d12a70552249a115d55882d9c19ce17170f739febc14ea0c4d5c506b856189a66bf4d12638563ffeaab1044287c1414def9510b776985612c2099b0416832541a36088706466685610021ee10af082a5c2c6682150532823d4cde99215840fbc4943f3da21584a787c15042b0c550f26a3893782baab10f91aef03382baab17e10826fb582b0d0f5ddc73056189a8e84c60ac58cda829f41585fa8248c9909d4158f26b9093282b0905720aef4a51c49a41584c6a3893882b096104cd82e6c1a361e9b04438211c17f6675ee40ac26350d498815d2d0a6893e02baab104829dca542b19015d558831556561a015e372bc493802b1fff79f28315537ca8fe505e8859dddba2dbe50f4b63f9619e21fff5558a1f942fa21fd1053bbb745796187e5da94bae9480dedbe584baac69337cb1fff044085a9c182e17175ed27cf963ffef5e50b538369c16ce0ce70bf38305c3c2e17170f738325cff5e16330f26a19631bcb66bf06537d7963ffe96e55ddca6b9553ca08890644859dc16ee86a57dd2a9d958aca0bb6d4f2c7ffda3ca1f5f0b6f82f7d4dc9d1e58bd68798c3ffe8ee505de85ef411fe1dff0b19a1a95ddcb0cd70f94857d4d5e98ee58f31b5b942c26d2e4eb72e1b95a5c996e58678aaac494d9a6e58fefb1b963c9ab5f8c372c7ffc2f7ef1250bbf76b976bf28584cd72c7ffc2c7e0c5f049f828fc136e0b3f7ed274b963ffeaab1435299dd5f74a88e56e72b13442dfddce58bd68798d556284e50f0e85a0c3d0617ff0b6ba4ac5be420b3f1fdda3e9309cbeba5062aba395374ab5f947427a3963f3e1ed753b2b019311cb1fff0f91afd94183e1f1f05cf8295dd74a59930f26a18937ecb1fff47b282bfc2daea7652cc9b01931ecb1fff6bb2b1e95cec9d7658fffa9d95cecb8765065f69d963e52f564e3b2c345dd94987658fffa0d942cee1f1f0faf85bfc3eaeb52962b29664cca060cdb044d87c6c88d2164d7b1260d97eaca59930f94b15943e6e0c1f0fcfa18943c9a161efab2c7a5c2dae1ed70f2bbae9418aaf124e2b2c5eb43cc61fff7bd29664d22ca0bbd0bde823fc127e1dff0afa858ccd5e991658fffaaac59cca0aff0b3b87d7c2c7e16ff0b26a6894ae06edd8e732c200580ca1f41067b826dc2dee15f50b19aaac4186e0bd96e32878cc1a662f15049982ccc2fe6160b05058346412320aa16dd299454623e0b69124a9bb33b8cbf8650b798e3fc5afa0933049b8582c3e0a1fc51cb782464551a1637363fa8b13f0cbaab16dd287f5dc0ca163705a282214551a0b650fe2824ddc71283d0f032eaac4c606396ee032c5eb43cc6d4f963d2878742d061e83059f879351f4b6f754d127de963ffe1f570f4b85b5c3dae0cd763d2d1e5c3c9aeba4fdd2c5eac490242d2edd2eaac4c5a59ba5fc428feebd74b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa756c2687d04146216310444832242cee0d7705bb833dc3f02164158ba82f741a7a09b74d12a12354c29d84d8fffb9e357e1ae04d048ba2136153e1eff0436879b5bfea1f7ef026c200562eabf8d0ba08225d0119bf8d8fffabe353f1b0aff0fafa22335f1b17ad0f31b8c34150616830f099f5bb2f1be425059f79e362f5a1e630fff828742c3a0abd05de85ef412260d13068b857b43fc608ff58ba82f741a7a093f048288a943d5609ab06d582eac2f560933059987ccc196616b30fd985ecc109609f306c582acdd31a0cd70f949abd3331b5d756b307a6369ede089b0b8382a1c3d8e17c705318318c2d860ac30b1cbd0543fb28f1904f777a362f5a1e630fffa1a34157a0bbd0bde823fd62eaa68d069e824fb4d1b09054184bbb930d1b17ad5f86af2343c3a0897067b87bfcf13ab17505e38346c1236cf0d0b6bbf23418aa44694d127f2361a7a0b3ede46c20043ffed88d0fa0822242cee0d7758ba82f741a7a09b7678687a5c2bea848d8f948f48dd6124e02ec46c7ffd211a1f7f0fafac5d5111b0d3d0fff858fc120a8e24c846c2005c61a17417652a02361a7a090559866fc363ffe0817063b85efc1afee30ce786c7ffdce1a16e70b5b87d7c17be920cf386f1c343dfec438e386f6c355beafb0d8436879b5afe9db0d8fffa4c34120ab30d700687dfd1c4a163ed986c245d1c4a09e6c986c35dd8871e30dc68685f9c3f6e0a8f04af82d7c18fe097f58ba834f5cb6a0a3ec686f043413020ca9055487aa4134e09d7048782e3c189e90150587ac5d55562093d04828253d042aa215044287fdc17ee6b29050c704362cc6920d067685b8c162e177706cf8377d941a0d3f495882ffcd1fe09057d06825d415ae54c12cc97e836a982aab1052691e5c3e524d9f056b7283618aa0c4d6eeca81155c2a8044c906c33c5c01a0a8104708338416ce0ce70b0bac5d41a7a1ee74206b60343c9a22a50f55824cc3f661e517e8a8329b081b0a750401a6035b01b093d064b660362c661e4d746288a943d5609330fd9a2bd42ca28044f006eefd43eda1e77054f821b43cdadff5ebfa878fd6fea16330f26bdfd31feb51f919c07dfd611eac6c8dbfaf9cd42bfdd7f5e3fa829441a7a5b7f2cc971fd7556208d704ba9fe7b77ebb3f5059b8207c183eb175069e8587c127a9214d9faf37d418aaedf556fa87d9411ca09010f80829b41ada0d3d6bba7b7d63d02adf5869eac5d39bebc5f50f40ac5d4120a22a50f55824cc2ee6bf08e2fafa7d42eca0c5f500a87f7c2fa68094f4fae3bd417bad1f5042fa3a14149a3790e8faf305543ea163314f7687d703ea1e4d14f7607d653de1f23777a82994120a8214f77ac5bd4aede225f297c63bd762ea1f6504728339412021f010536835b410bebdb50bef858cc3c9a9a25797a8595d15eb1f292aa97cbd7556288f55fba82f4c1a4a17250f928e2e440ba821505f5878bc1aa20c65053285a94110a09330f8887ebc2c161fab0f35824641a321ee9043485bd4a6f21e7d5ce88236311eb0a750482a08549ede0a65044d8897c2bf6170705439081b7eeb0905410a82995556216f52bb78897cea72089b736075dd610bea7755eda85f7b4eeb1f235558bcdd42cae090559aa8e2e417d609330f65880f43ca9f37584baaaac42caa1ecb04e58372c2f960933059987ccc2d660bb30b798302c17d60db30ff985e2c18e60b4b06b582c2c71720d5105a88340c19e2aab10482915e410220af12db485a4362eb08010fffaaac5966aab35593a87d0417a21631064485a9c17ae167705bb833dc3f0216410f4bae9d4136e09754158b3e14eede0bb6dd3ac31542dea8a754d12b1055d2c216f6c53ac79357b6a16f6d93ac7ffd48ea0ca9055487aa4134e09d705078243c151e098f0bc78293d202a0b0f6a3a8793528e9d475f23aa51d7ce6a094ef23ac58cde029a4758bd68798c3ffefbb5050e85874177a17bd04898344c3c2e0977047f8335d40eabcb5049f681d618aa476f6fda879357b6a1dfeefdaf598525f2cfb5625a877fb9f6b163327b78226c2eb6170705439abd417eaf41563149fdd3f76b1fff6eda82bfc182e0a770faf85efc3eaec8155a9483155076a1f234a0a87c95f0f183b58fff85bfd7b6b0d05759a776d70b6a17e70fdb82d7c1afe175762da82635d74a0c5572dae1b942fa6aad4e2daef2d50b0985b58678aaac54d6a17d10fe882024166e0cb70fbb82c043be21697775a82bdc2fa692b14638b7ad42dea8aa0ef5aeaac4131a735af75ac58cd6d6a098d0f26a0a943d6db6b5f35a87adc2dea76def35ac25d59e11a6b58bd68798d3e6a84b54e5a831552562dcb5615a82a0c2d061e130b6b825d42eea7d6f0bfca0c23856beba52c7f825d58871bcb58bbab90e3b96b1f9f5e7c672d62f5a1e636beab6b9535ca16830f418784c2dea8c150bffb12d61a0a9c94c25ac33c5556208e1067082d9c19ce17173fd78329c14ea09750f73859443f66093305f58e2e5be6a16333b6f77cd76cc20c96cf9ac26354e6a17173fd78329dd74a09750f268325dce6b17d34d8a69cd70e6a0c5543f261cd735ca0905759a884dd8412c014f59ac5f4de6a9ab358528b4cd3966b080106a085a24174ec764e99ac20043ffeaab15dea8274c2fa61f251c5c82fac3fd609330f9985dcc2c161ecb0b99836ad8c6a1f4105e882224191216a705eb859dc16ee0cf70b7b87ca5226a098d0f269664d35c99135c71a826dc72de7847048c834642c6e47a1049b830dcd8fe0bd97092638d765720919068c830dc14ea6c7f05ec96df38c6baab1561a831553962599304c6b07443e529235057b8325c3f3e177f5e7c648d7e4aa0cf16f84bf0d5d5aaf178fe1ad86a412320d19363f8c654b851ac358fffa60d411fe0aff060b829dc131e1f5f0bdf858fc2dfed83504c6b5b93b06bad294712660d66d7e803505b38339c2fce1e170b8b8325c41d21ee70f26a3795344980358bd6abf542c3a0977049fb04943bfdafd5f3eab5f54131a9ae56104884dbafabae2505efb6b93cfab) (ReplayFast.packedGroup 5 0xae356568287c3db24aff0482bb2b418ae0975223093b1bd95b446176e86b2b618aa1ed9505687c8c2fa6093d0682a12b418aed045570a612b7da5a094b05a585d2cd44a09330f99832cc131a1e330485829ccd0ae0a756ed0682b62f3e1e4d0b19824153e5a0a6547fa67cb7265a47974796823d544518f2d8f828221416de0baf3f99982943c160d0b0599832cc2f160cf3799685ec43ce20d810b3487ce3e65b0971116985cc4533d932d85ee88a943d56093304a5832941006cbf1047aae0e3da5b09d91e696b4b7d05a098d5a968369d6059b52d840087ffde25a0d410b4482b9c142e0917068b87c5dd94ac92d4ca68279b925b1e4d049e82a5be25b1fff731685a9c156e167706bb823dd1c5a0c550f2685bdc2fa60b050f6c824f57e298e2d84db834f562eaedd104ec87a5bcc5ba94d0fffb50b5b45a0b0363e6833fbb45b1fff711687dfc2ebe1ed94ca6ac5d42c7e093d0b2685bfbc45befcd53e6b0d35585a994d0f7f821b43cda1ed96ffa6b0b63db2e30d059f87935ce6a17feea16c7ffc157a0cdf04ff823fc3db2b1754ca6824fc3c9adfa0f416e3f35e05a0cdf04ffbcf33e05b902d5816c343c2c9e894cc816f00b4156e08f779e6700b63ffedfcd067f85d7de799dfcdd7e687c5d0f99efcd84efb1f335f9bc7cd0581a1f331f9b1fff0fb085a9c1b4e0c170f0ba9f362e2ec7cd8f6cb8c330f9b1fff79e682b9c156e0d0f04af85d7c19be09df5fa67cf37e29a17f90632829942cca894d50e6835dc19e2aab10f6cac5d4127a083d115285bdc3d5609ab06d585eac3e0a0885049982ccc3e6616b3049b858dc2ee6160b04a58212c13e61feb0559a59447172ea04d0e6c20043ffec2cd0ba085b843dc20a890b448285c122e0d17044bbb295e59a0a510f31834f5ef721ed10fcd8296c1a360c9b041385e1c1b5a37b705d67cb36154e09d95d2687c8c1a7a9a1504f370b362f5a1e630fffa3d35f19a0abd05de85ef412260d13047f8335c13b2b1754184bb3e41a7a0a7540bc7e337be9ae8cd5f86827642eade8cd8bd68798d7e9a16830f418784c3dfe16d704ecac5d506120d3d053aa5e337e9b1ed9700677d363ffe1f7f0bdf87d5c13b2a74cc7a6c7ffd529a874d0fbf823fc3db2a74dd8baa38557499874d8bd68798da69a161d055e8344c3db2b175069e824fc2bea998ce9a6f0d35469a0bdf74a668d37069aa54ce1a6c2e7dd299834d8bd68798c18aa9a2522348246c1a360bc774a682a0c2d061eff249787b6562e9a54ddca6878fc167e1ed962fa6e537329a1ed97d86665363db2adf4f4a6c7b651a19a94d853f87b657e19894d8f6ca4933e29b1ed90fffa49357c9afe4d055e8245c1aee884cff26f793562e9be4d853fafc33bc9b1fff4726859dd2c9a093d0b7b639363ffee64d047fb7e852c9b16336926799363ffeba4d0f91b49342c669f8cdd26c7ffde49a0a170b7f85f4d25620b055e8a7c936127a0a976e5a749363e46e24cc926c7e3d7771e24d840087ffdbd1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xeead05e8830243d4e0dd7053b825dc3eeec7ccf756c33c42cc61fff569683214150a16850f428359c2ece17370b0785fbc3fde0d1f0b8f8227c193e1e9f04cf827c42fe2) (ReplayFast.packedGroup 0 0x3ffed1ad045482e9c17ae0c0f04c785e3c149ec7cce8d6c33c43ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 46, 65, 76, 86, 99, 113, 152, 155, 168, 193, 205, 207, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h46, h65, h76, h86, h99, h113, h152, h155, h168, h193, h205, h207, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b49 b56 b76 b77 b84 b96 b102 b103 b106 b107
