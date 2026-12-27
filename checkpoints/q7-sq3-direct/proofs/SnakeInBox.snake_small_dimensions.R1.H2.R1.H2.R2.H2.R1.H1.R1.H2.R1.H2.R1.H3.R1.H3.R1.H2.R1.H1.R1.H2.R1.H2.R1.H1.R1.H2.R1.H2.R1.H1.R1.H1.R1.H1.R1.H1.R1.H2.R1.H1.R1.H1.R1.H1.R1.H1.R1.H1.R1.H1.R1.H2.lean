import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926082057)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619751945)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412517)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687948871)))))) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 48933166964745))) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653068499) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474257) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 62129722499121)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4538783) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38253281302))) (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39058980934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39864483934) (leaf 40535769206)) (.fork (leaf 5128759) (.fork (leaf 5210681) (leaf 42820592185)))) (.fork (.fork (leaf 5292669) (.fork (leaf 43491762747) (leaf 5309055))) (.fork (leaf 43625996859) (.fork (leaf 44162933309) (leaf 44297167421))))) (.fork (.fork (.fork (leaf 44431401533) (.fork (leaf 5472915) (leaf 5489301))) (.fork (leaf 5505687) (.fork (leaf 5554845) (leaf 5571231)))) (.fork (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))) (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 47116083781)))))) (.fork (.fork (.fork (.fork (leaf 47250317893) (leaf 47787254343)) (.fork (leaf 5833407) (.fork (leaf 47921488455) (leaf 5849793)))) (.fork (.fork (leaf 5915337) (.fork (leaf 5931723) (leaf 5997267))) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))))) (.fork (.fork (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))) (.fork (leaf 6259443) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10011ffe653d4205013281dfc0f0a03c321e20a20d796208008fff3299210241d4e0eba076383b291d9c51062e838ebe87ff994a11df607aa07ab01ec40f6487b42e4322bbae83c3ffcc86285b0329123bfca8563c3a1ffe651e4743170f074b43ffcca308ebb0765a16e0a20c3afe1ffe651247bd03ea9a20c05b81f1d0fff328321eb01efc87c207c517e410a1204c928b922bb8089143d20bb08fff321b193d90c4c0c4e0627818a0176c0fb36fc82285815360548054b0e84c32243ffcc90807d803ed01d281ecc07be07ff82738c66e0f8f72748c2f7264c3ffc149e0a5e052d83ba91e9e8cd22f332142815340a8b1f97231a8090264d44f8c23569618e8cdb034501a5aa3cc1001756c3c471e2ba9b3d124c8d76423c019b0102c8d2b78b10fff0669192290a140a9a02a402a58c912079e479521120ae04552c6ea0191351b1e224d057f036f80de40dea037f01c880e480e5a07cd216e81dd4e4a31c55a2a1815668a7304a72231c08d8845604f749ec820023ffc155457b907a7b6074129c8966046395cdd08d88dd64228011581b14082b46cd8211809c457df0218aead8788e3c57447d547d87ffdef787ff814280f3c84482a973983820021761c896874107ab83dfc1f0e080705db97e410a12050a050b02a6c152c079a43c821324bb3e8aee1833a24680c146455285799164a14607ba459982da890ce8f77434f234f90d40866c066d8337c0d2206be034401a501af47d2a086432fc59ce82ce83dd42ab814b61dba426a2343d0cd80d4e05b55d9caea015c08c0fc2dcca20c64462fc837cd4777c2a6c152c05b803e403e58b96e9f18435621ab90cd80cdf06878349c1aec0d2628ba5dd187ff81f001f64d10602dc07c985d9219251ffe63a93209a2f5817ae06110655819581d36076803e003edc1f64e3e803bb21320a20c07c9459d8223c14bc0a1e2495175610a140f3f43cb2bc2cc0fc3ffcc81a874903b203c2c1ef580521ffe63fb473983aa80efc0eff078721e30bf46e3e80284814280ed8877a426482978111c48a9a77563f3420a03aec0ed463e8288303afdba356d8e1ffe63e707d981ef81efc63e8077538cdc1ffe5b9544478f8f848d6379826498f79104c0e86074f98f7da20c5c211d1563a41cdd0bb244e702878c008040042ec37cd8c78a8ab6055b83d5c1f0c0f87040382edc1ee4df90428502a6c152c079a43c838e1d14bc63860ee163c368830f5bb1d72293c155c055005538297814be63b02fc82142815340a9b054581520bef06370077581dc90c1538520c4c63701ddf63ac68830f96afc821428a20d7fee0e70074203a401d30be6d4d06080085d847ff98de50ab40ab6055b83a181d760eff07ab83de80f7c87c007c38201c176e5f6c428481428142c0a9b054b01e690f2084c92f9b03dc9c70c50afa77b0aae030502d9c914484d443442336c1a7c486742be22ccc08643a1b0f75609a452782aac0aac0aae02a802a9cc1965fa207ff98da5104c094b074b23a6c0ea170ea11960fff04e70297c14b6636047bd83ea90fad804a17648fff31ac22aec0abc07ac07bf21f0b000d8031c69e8f6a07b581ee0bec4d10602851544c7adc2ec90c92e3364308818501854061607a923348a20c07c9422402cec2046c93206c783638c6740f3f428515346f7a42839118c165a10570aeea78551062deb81f201f2c0f4a6fb1233480a140a9a0545815201e6e87927187a10c8213484ec03622362d1b1c8d8a03630363c0de00e2f06e5036f81cb43a2029e038b451f168b2e046b8f7748c349f18061714309d65417611764ba1b1d4c387b4165e62d16629b3374c5a486c446c5a36390d948d8a03630363c1b2c06d406eb038bc1cbc0dca037a036f87bba0e3a0f8c18b8c08d888af2bf7a253909b009c605cd025ed0bdcb077447d02f789cf20bc7431a0a468324a22dc118e447c44a7217280b98094f0657aa9710cb0066c035b035d87bae862c151ca203b11962c59f0201f1977389f18435621ab90cd80cdf06878349c1aec0d26a2e90bb24324a2d3899ba626d314b18a7813be89c60271020ad08ac046c436a236a90dac8d8a036301b241b7606e406f3838d80d9806f10719817b913e6c61a456b814080c3404224657a23dc0b984e7904a7327b8d9bc37590dd8e1f946c50363c173406e406d5cc9684e9826ac1354082b442318a1513d608af05052379d0de88d8a036301b500dc20e2f036f614d82ec22ec90c92e1c8423621b511b548d8a03630379c1c6c0e5f0505217b909ec0bf7061d832bd0cb02b266bf0018b0178e9dc67baf040045d9230380c101f184356235691ab68d5e5eeea19b019b60cde03388363c19ee06820693833b80d2c0d3b06a501a000ce00d9a06cf01bb00e38624244e9826ac135405ee4415a2ba8108c0431440b215c811f404782a0c3545c49341001176489df44e3013880bdc882b456b8105808ac0422440b211d811fe3c80432089268200222dc118c08c70235020ad082c09aa31050ee710c401f184356235691ab686ae5863a19b019b60cde066f8579510960d0f0693835d80d84069606a5035fc1a4c3c5868ba02cad0c7c07c642e5019310cb88b7f9b193e0470fc8277d0a0209f3437821bc51bcc8d8a036301b241b760daa038c0371c129c85c499270dd646eba1bb11b1406c606c7836ec0dc40dab0719111f10ba1324e0bb08bb2461f8181813ac09da1ea9a2d987c08cc53459793374c1eae13e30dfa30b80be809ef0ee622fdc17fe61c8446398730129c8dbb46c501c800c3886582bf002f1d6c421ab2129e05c426c62172b0e34283d2cb211b2116e08c616bca20ad11fe047e020b107b8324b868d1b140dbb03720379c1c8c61ab0657af920170e0a0f44630231c08d4082b44a7213f111ee33b11bcd0649464d017309b1885c404a72cf01a8f7325a0800893242ec22ec90c9286d406d701b840de00e2f2b9d118695ab6047c0228011a81056884630a6a1b791b7c86c606c781bd01c8e071c0507a2ffc7c908cc702f7339e40b980bde05f582ead16fe28510311230c80c9886be46bfa1b050cd80cde0338833dc0d040d7603370356c0d02081645e3a11e00c680fba44ad01f85190e8fc6449f23ff80fc8847e2a02a1ff809228a46451383fec106405fe03ef23fe81f7c8fce43fe03f491fee0fd643fd03f691fe44d311fbd4c9344a722dfcb24009660244132591b968d8f14288367808628ada0311230cb088c1761176486c446c5a36390d948d8a03630363c1b2c06d40378038bc0e400dca037a0391c1b7c3ddd071d1842c8c34846a04578283d129c8bff1f2422598173405ee673c825ed17568bde047d02dfc178ea851031a01889148c8c3204dd017f80c98bde106bf2336c19dc0d4a3b7705d845d921925187e05f4030e227bc3b988c9a032c011b117ee3077445b8231c178e85ca04a7218b8129e2a5c488e3dd7b07621b111b168d8a036301bc00de809f342350a0ab06e013e90de086f146f3236280d8c06c906dd8379c1b54071806e39324d141485c42e970bb2461f817d03b988bff0505a379d0de88d8a036301b500dc20e2f039001b780c388b8799270bb24324a3ffc187e099b0267026781ce60eaa03bf03c2c1e1c878903c503c68179c5fa3428502858142e077a4779344180f02b224059d840b97766493206c7828290dd808c704efa181877ae8b6603c232d8c11be88af04a7236ed1b1406f0071781c8009f4d927175f0bb247ff97fd50a12050a050b982011054099b026702678133e0e73075501df81e160f0e43c503c681036041005e702f4ca8528b3b2883078185d9219251ffe601845eb018440c280c2a030b032ac0cac0e9b03b402f28179e0fb2479fa1e59595284c906c7836380dd80e3e237ea42680c0c604f03e4a2cec4028181f436a236a91b1406c606dd8379c0de26054455302aa8141684ea09f5603f100d2283914e6101e21bb0c3f05770e6a50c2085b2066b03e99c07e602770188362840280bae500d236ec1734c18e153e05421c66980791b1406d4037815ce809f4894e427501b79410086c60de9602746c5036ec1bce0a0e4505a11a8118e04ea1831d0f3836a01bc01bf40ab37010027d9aea213ba135404f859550dbb06f382539410088af027550f387ff9803d0e92076407bd83ea91f5e554228830f8e87ff980201efc510607ff96e5508903e3ebf305c4105d937ff91576055e03d603e28ab5c8aeea2e551062deb83d6c18f60f96079ba1e49099250afa6cb5fa32ff697fbd0c220e9a0767df63af9ba181aff641f5afcad7fa908297e821764864947ff97ec117ac0c2a030b019581d360fb246691441814b41f1843e4b53441ab48d5b47a92336c19bc0690034717f3016765f9f022402878bf8492a620470558055902cec08905fc24362236281bac04f1426c5fbbaa02236ad1b1e06ec0383013c581be402e0d888d8b46c501b180da806f4046f2c57c116e0f3f44f309fe87ff97ea81d2c0cd228830296af2e43348a20c0a5a060b178b51d148826b7af0789a8cb0414025201da2fcbc2abcaa288d8f06c701bb00e0c306581150414288316f5c75fc3ffc0e92076407d523ebcbf0e8748076383c281ef40f7b07d583eb8a20d799e0800df7d420503a981dfc0f16288301e01b8425f351daf05d86fbaa17880f885f77288307ca857707e4ea9c41001bed8880e020401d08a20c07444669179c6f7041761bec485e003b301f04bec60eeb6883170843e45441af9ad7d7915dc533f03055f388200224c9be8884090238811c81d740402040503af9be6edf4f03a8a2ddc92356d8e14b409ce2fa5219b00d587c6219cc0cf72e8e0a651124c84c210f55f4142ad0334af4057ce81ee4568f5f97a273819a40a5abc4f5d046ecfdbd7852bdf34af99df3285775bd786695e7186695ecf84a5dcb8866903ffcbe4c8470075d03b1c1d948ece288303af9b84229a3bde90fff2f8ca105009480e6a03aa03b2d0ed05106075fb70840ea48a5abd9f06496f8aa32ac14af7bd2be208f0a07bd94418bce379ce1ffe5ef46f83a3bf80f0cd10603c03708414b43b5ebdf8df0043a10ca780e88dc21052d0736af7f1441ae8c42bb8bce379e21ffe07da07bf14f0915dc5e71077521122ea2c3ffcbdd25edf475303bf80f0c8788288301e01b8425e711daf040047ff820380e84074a43a614418bce253416e108736af6ea3aeaf67c3ffcbdb0ded06f67a16e076543ffcbd9e875a076523b381da651062e1814cfc080085d847ff97a8d0ab40ab702ae03aec1eae0f7a03df21f001f0e04c92f5422bb8bd728b2e183c81dc1946a0a5e61195ea942d802d9c5198877065d706b58946a2a7d0824b2d8c15560598046f222dc4cc816520b30a0661ee48b3b050f0112060cced561ffe51062f4017a390ed00fb243e4b7a64ba6c5d6a0eed0b3b2f4883e9916dc49f04597841b031f379e616cc05b819c6c9f087ff97a241d7e0f8f47c75e7a87ff97a101d960faa2f38de77af4121292e83d79c4bce779de1ffe075e07bf21f081ee6de71ba515e7194df1066b7d15d36ba7d0fff2e9b16d8dba7d74861f5e5d441f1d0fff048d02968bccc8748078503dec1f548fab07d79761c7c7417611ffe5e5c42f083a5c0f820fb603ec21f210b71570e1ffe5e57477f01e19ba0e1e021ffe5e2e03ed01d281ecc0f7e07c7a2738bc6286080f8c21ab11ab686ae46af219b019bc0cdf0338833dc1a4e0d3306bb01a001afe0d2603380459cbc6484322db1a16c0143c5e33452d976a47a7d7652ee6578c28505746d0b600448b72b09ce2f13a39f80e840e9e03a221326a3e42ec90c92de1442f6018a418ac0caa07cb37861098451622f0983e7db730b12960cb04c9059d81120bb2d0bde0993782e0b605d9d43562357916d4066c0338975b4f8b5773cb864568f42d81746dbb3a86062a6881ab11ab686ae46af219b019bc0cdf0338833dc1a4e0d3306bb01a001afe0d2603380459cbbe00a1ebbdd0a5b02dc0f4aaee803d29bba4c9fa0219176b41e6eb9984270829fc1b1e04f1472d0375920100d8a0559a37ac1bdc0a6e02880ce513dfcac954633023e80c888a2b124d52bd05b507c682245dcc83d603d6d0b716e1e1ffe5d9f2e8db76750c1006ac46ada1ab91abc866c066f0337c0ce20cf70693834cc0d6c0d760340035fc1a4c067008b3927c8a140dda907a7b21a91b1e5dac03cf34efc32643ffc93de52691f35040044993521115140a7b0f7f21931127c8418062dd15c87ff87c783df47c62e8dc10010bb08ab7055d03ddd8bf83d1e1ffe05b80fb5064947ff812f8bb1c86542e8307da87ff976190e900ec703d883de81f5485b8ad350fff2db1a16c0bb0285b81ecd0fff2ebf2132476543ffcbaf685b80f650fff026481d280f7c0eea4669175b81e9edd1b6a42229e87306d52e0f3d497990d50cef067b819c24af43ffc12345d5c2eb1a18441f565d2a0fb10fff2eac21d040eb807aa03df21f02e9f43ffc1f5c0fb72e950fb38324a3ffcba985d45465581d301d9c07b407d922ddcba488cd2ba33064947ff8329c1d3c0ed307b7174f83ed575050e900ec703d8dd2082dd5b63836a3548101dd74e116ee5d282e9616d8d1ef574960ee80771ba0d31842e8d174a4ba5a5d302e97dd1d82248770ae940fcbeb4d411243bb4252c1cdc8b77b6c704491ddf0e8703af03e2ae91c3ebee90517de4f8556d516ee1dc60b743baa1ffe07642dfd8faa87ffd40682d85bd7852d5d11822487528597dbf887ff83e3d1ee607c907c703afc1f2d724e19a4510608b8048c8ba06dd0a07cb5cb785d9374150bd8044802dc5b63ae18816e2b47c3ffc0fb40f6607bf14f0908905cf76dcaa1ab10cd80d761367bf2e850f01120b72adce82e7521ad91ade866c066f01af00c8c8c8b50103f2e9f973259ae6fc3ffc0aac398346df2363c0e3831941d9a8e6603cf5736d0d7c866c06bb1f1d820023ffc22ba8d764336033f81a5653c36e662296c1e9e848106350f0714da681821ffe5cbe46c781bb00e3845fb1d9a83d3d09e2b9980240831a809b03e010f3d0fff2e5d8ec143cf43ffc93de338e1f350e9bb8835c8c07b981f241eb60f8e03c081d10b926850a050b02a6815360a9602648f54db9108b2e059d03e2db94415979e2d05d845b501f194d9e8d76435e219b019bc06a606a701ab00d640d6f059f07d6969655a3db9108b2e059d03e2d20cc106cb853383e450b82cd8863d0c7e0b605c8568830f5aae2e214240a140a16050b82a6815360a8b054b171d8b8ee3a2607ad81f22e3ace8987b9ce89875f42dc8080084c91d1301e040e880f3743c933c59b8bc0b6a0f8b3718175fc8a5b245123d29767ca6cf424082129ddd4c9ed08647ee2155c376898995c42075f03dcc1eb6078103e401d10b888891a02648334814b40a1e1a12248c820108e5a46c78363821343d2f1aa68422cb8523e2e2b2e0cd29e2d08cb744d0fff0209020981d2cdc346883016e0745570dd167651061d155106074521122d90d4418b7ae3a2a1ee685b8ab6b5b63648d22cec099246021ea9a2d983b14334831f25c1e425201da01d7edc1f03a922ddc111f6d8eb7b76f5e0c92dc076e09a32ac0cac0e9b03e4a2dd809925b73050f5ba2ae082252cb7b43a2ab8188faf07c722ddab4d42dc8b70e56536dcc211207cb570001d1407c907cb03e38ad34dbdb9e2d5be82df716fe50fac0faf03ba22ddeb4d4fcbcb70e5bf143bb21320111e0b3b2db9db83ab29b6d8d111e3bbe12960e9b03a8039b916ee088fb65d49e12ded96f64b70e5bde2b4d2132408905b73050f5bd28324a195008916cc20b616f5a16ed6f5e12960e9b02245b63852d0322d16d422333e2d0bb24324b6e75b7428c2a030b032ac0cac510603e4a2cecb70691672dd92ce390d6c8d6e435c219b019b60cdf06c3034d8a8600f5258afa379d0de88d8a036301b501b16802a1e7ebd61435b235b90d70866c066d8337c0d120d1b068f81ab00d7c0d4706c3034dadcdc335aa36d6e791f5e5106ad355106b73153c245775b95a88316e1cb72d6e56ad34db631f2d08cbb7210fff07d901f681f545b2e1f1f5b8d43eb03ebeb4d50bdcac08db8348b38296874a5493e1ffe0f6647b581ee2c8fc1dd992540a1e03cb36dd50db48db746c50363c1b5608df446f258c0115e80f60930b15c125f0a4f2db8029783bb4296c1ea4d4d10c610459c671cd6a5035b235b90d70866c066d8337eb04c2ec90c928fff2d97218980c52062a062b0315c19540e9e03a803b4c1dac0f1707b703e1c1f6c0bcb02f401f69b6608a17066916d09165c0b3707cfb6cc9097c05560264117d0777d6cf5097c0556026416ccc777d6cc81f3edb3445570156096140eef426102cca2e7c2e1a1b142cca2fa5458896183bbe167604c985ef0fff2c8716c990a600e7f075b01ec9aa7751de1ffe5b21474f81da8aa703ece1ffe5b1c474d03b3cab461f6219a40fff050f168f90a140a16054d02a2c0a900a962d8303a581d960f66079521e79b2428d8f06d5836f873063858489b5a552d72a226c089c089e04a501cf11cec88db5f00013240da88daa46d5a1b591b1406c606c781b241bce0e36072301bc40e0c26a247198ecd40b048b0642a802a9cb4d0d926175d5a6202648ed5508e008e7073501d501d7604a20757a1d590ec2d90a1f0001d49b57c26a246c7836ac1bd406fe0717038c811be88de45d721140116e0b2f0324b6abc4cd40b9f4559a332c13dc0a0b6d5b013847594296c1d64da82046fa237908a008b7059782ec9b5560ec66d57a363c0e0c071ca9bb0649471903968766642c21264848105b3031a8b52c8d8f0719042c1175c8b7f02e5169bd15be05701276233780d000d070685825c8a80e24fa0e0c071c1d9a82c190b048560056d081810cd80cf706a301aa41aec09265367a191111de0620062d8be9c58bc1b511b5686d646c50363c0d920e360383038cc766a058245d722b680b944b6307632120416cc0c6a1030216a90cd80d4f46bb0336c1ab47c7617648a0b44e98271809f48bef0bdd0649475b82518194c0f33478fb648509920d8f2a7fa36ac766ab110303f0b0a2d28a1d001d6f251a09925a4e19a9d15f844d81138113c073c473b289350da88daa46d5a36280d8c0d8f06f3838d80de206ec6df50fff2d042226c089c089e04a503a590818081e2d05a1558155c0aa72d0aa236d176486d446d5236ad0dac8d8a03630363c0d920e06071b0373c0de206ec0383038cc766a0baf458321609b33a0566058d815d913ee0c0b925908db46d521b590d8c06c9037881c841c660baf525b0e76846da36ad1b1f65261ffe591c2cd503b281d96078607b301ef8b2428d8f06d5836f8b37e498107ff83e69b3ea0eea62aa53d6852d0e60c11bc88b72cf4167ad0c0c0fff2cf29675c7a7c3ffc93b240460fa31167467f35a8c34043ffcb39807d145b30ce353e3086ac46ada19b019bc0d33036101a001aff53721764d4046ac521b110d948acf06c5036581bac0e0a071d558787ff92765a9e41f184b93150101ab48d5b43cf23d3d19b60cde053d53bc87ff8293c0aac0a5b052f164451e9e8eea6cd6a7c610d588d5b4336033781a6606c20340035fecb943ffc93be49d90fa3592942380239c08e8094703aa03aec1034081f025001288b33049220ec30bb2645ea363c0e0c071c92890b0a02649662520108e574396236280d8c0d9f036a0369811be88de445b2f8004654295cb30c0b2fb2b71f1843562356d0d5c866c066f0337c1a1e0d270699835d80d84068006bf83498b2e28a5e052d81d491d649167a9b906496ca4a363c0da20da706d5838c81cb410b0446fa2379175c8b87045b22329195ed90a02e601d490c988ec645b31f498c61164dc0ea491672b52831291adc86b8466d8337c1b0c0d362ca62296c64083acab2928d8f072d594085d921bb00e0c071c1d9a81609160c84f14567bb368324a38c821608bae45c3832bd0b980ec645b31466824b255590db48db646dba36280d8c0d8f036901b401b5608b6446f364284655647caa76ed56197e187217648649461f8332c180e187a1b1d644e395219260eb40efa07abd69a87ff839a81cfc074a68af954ec63c4431e43035475838301c72b4c43ffcad340f6693c70fff05971642516763b2e14bd5a4a1ffe56ee428481428142e0a9a054d82a2c0a900a962b4f15bbc167607d803a503a581d94078607b301ef80f3c8f2a42ce03e69ae64891a07ff95f4d0aac0aae02a802a9c14b60f4f6c49a1b111b168d8e4365236280d8c0d8f06cb01b500dc20dd60378038281b6406f40713839981b7c0e5a071d0ecd4b170046c4228022bc129c89662bef07c60afded7ed02ec22ec909b009c602f722f78178e86340326235f919b60d6605ff22b3c15b41606116e08c70463011a8129c848a04a79602d176484d004d5817b917ee58a72c5424bc4f8c561b02ec419251ffe065806190316c195ed8994336033f854b8905e42e502e5850c81f461a4e06c20edea197108ec0b7f09655833436a236a91b568d8a03630363c1b7606e406f3838181c6c0e57036601bc40e220e2a039081bb00e0c3b352c3b2231c118c094e4415b45791354050113bf05d84324b6158b0d657e64507a2fdc18760caf432c15f80e5542ec90c9289d304e3013880bdc882b4569011585ab6842242c0b50780c3405764657a23dc129c85c902e7123245a3c100117649f184356235691ab68d5e43360336c19bc0671067b8349c0d2c0d7f0338160dd13a609c60271017b910568ad2020b0115808448816423b023fc124cd517092306496bf32283d1876f712b03a580a46dda1b791b7c8d8a03630363c1bac06f0037a01c70766a5821023621158105684e2afdf08c60235020ad1355602e115e046c4463020ad1354581502b4023dc2114365d0d988d9a46c501b181b1e0e3606eb81bc8766a100713bf0fff04a722598118e046c422801158105684e22bef95fb937308b6603e8a2b9c0910043146cda1b391b3c8d8a03630363c1bac0e3706f50ecd4a186282a0c988c320311224c90d6ca851433601700af042ec90dd8071c1d9a817b91356277e0c30eb2a3e3086ac46ada19b019bc06820340035fc20bc88ef04ad2170032643ffc4d44d70206c7836ac1b7c0dc606e581bc81bd406fe039101c901cb439832bdc83d3daf1e9f1843562356d0cd80cde036101a001aff5e1e0c928a7f027095e89193457a844638253914e6573a551d2b3c50cc40dd646c5037ac1bdc63fe0c92846c4507aefa9198c09ee91430bb24324a30fc195eab34429d032e8ae742d5b04a7220ad118e573744878283d1bac861e46c50301d276d5d70aefa86ac46ada19b019bc06c203400193118640c5b032e22dfc0b80105e44b30253914e732420bb0d77304a735ce9aea08c2e05ef02f1d0c6856fd0c99064942a10231cae6e846c46eb2375d08ac0d8a0363020ad1c6c0e3b02710ecd4141e8a0a44f702acd198c0caf432c046fdee943ffc0d7c8d7f4dcc219b019bc0b66035b0356c0fa2d74a0c4504e255010649461f829ccae74aa3a465d061c82ec230fc185c061805e3a2fdcae74094e42a10231c992c846c42e7011580c3c404310570a7304578b56d65541508118e046c422b0b445c56c10010bb08fff0775229786306898f06c7836ac1b7c0dcb2b7c95bec0fa2d7022b8183d3d18d45700435f235f91afe866c066d833781aec0cee06a5035980cdc0d5b0643a18b8178e8adf134a82059082c082b4463011b1115e094e44b3015082cda85ca53e553e3ac0d06ca64e2c55f86350193118640c5b12350c8792840ecd6b6bc18188abe45ff024c224bd08f4094e447b0150812ec59ba1fff5bb21ffe56eb459d87b287ff95a78167607d803a503a581d94078607b301ef80b380cd207cd35a9414ae56d24f8c21ab10cd806b6a2d3318362ff9157c1b1e0dbe69e7040044992176120d818f908330ce39647286b646b721ae10cd80cdb066f819c80d220d73034a036181a6c56a748b382d98a4228a8a2183076fcad38864c5428a316c0b800c874517a24f90c6cac910248020dc12dc0bfb05fd0215840b43ffca8003baa0d7c8d7f4336033780d6c0d5b0f8c338e87ff82cec7d9c1a501afcf84ead1ed5421f1d3b352a3b22c1915563c0e456929a2824c21b69aa4117fe0c92d6534535014d8128c0ca607adb5a11165c0b2f24910f5e8669159901e66850c2ae183b7d923204c8052f15431acea0b3b2a7583d190a54ffc617648606059d915cc625c849862a602c198a9e86c44365236281b2c0dd6071d013c94a59506613f455ad076fa13201dbec919052f02cec143c306a46c78369c1b5608df446f34f4083da24be19a45604459702cec139c0a57026495871154c0aaa0557015600cd40cd308042395d0e588e5a46c501b181b1e0dd6037801c800de80d8e038e158d887ac1dcaac3e0b3a07c5b439031f2106c19c724198673406b646b721ae10cd80cdb066f81a241a360d1f035f0351c1b0c0d362927bd0083031534493e63d2aac320772452f55f2aaf92296c1e94d4d1059d03e2d671c906619cd01ad91adc86b843360336c19be06be06c3034d8860cfe0a0930a2d2125f55c16ae18273814b455f107c5a1324143c30a62601842687c08354d1ea9a4020a9a25409452d8f4a8adad3bd826482878abc286062a6883d2914b6540948042395d1cb48d8a06c7837581b1c071c93e73d535f0226b5821343e1c0836063e420cc11672ae327f501e6eb38e687201ad91adc86b843360336c19be0689068d8347c0d7c0d4706c3034da927d502514b654391e95553644fd55adaadea15580990553a0ee5547703b922978a812888e050f124a82abec60a17648fff055d815780f580f7b07bf21325dbdd54e0aa8455a32a8aac8bc167654db4585155c819a5568a1ed55456aac645fd4324a14d014d40a6b029b01284128c0c9f19178132416760a1e18352363c0da20da706d58237911be88b705978c3f2ac242c19a808901a1c1505ee4278a302c2c142329102e085a042d822d9aaf6052407a3229eaaaac37b91bde8df246c501b180d924ede471b8ecd62fac19251556055605570296ca8ee8f6a04a3032981e8cb22f059d8334814f4556148b3a2cbd87e42cbc61f855532aaaa22dc11bc86d446d5a36281b1e0e361d9ad476aa1cb4da8f8c41b111b1686ca46c501b181b2c06d40705038bc1b4c0716071d02379175cbb350465303182c14192516f40b7b026482ceca9b4d5211755055605578f06aa8a43dbc1f5d5456aa6087ac07bd8efb0089004c9a2d155130224552986df2363c1b1c071c1d9ab9978324b547916f40b7b1fc21547c7de8d4da4717a888dd9ac2ced89d551dd0aac0aaf082da36f91b1e0b3b60d5064103204c3c8264d4778559317d8324a1298128c0ca60799a1430645f542a1ebc8b37a9b704c9059d83c7da9febb35471b238e91b140d96036a01b28c0fd53d10d888d8b62afa36280d8c0aae071781c58175cd4f2173f181f4863547685d921b110d948d8a06cb038281c74c252187e0a5b2435213841b1e0dab06f501c901416861e5f24094b1a808901a1bad3b3561294306a90949461ebd0448059d8287892488e2f4719236281b1e06c4a8ed09326a51a30583e308c0e0304019040c8006ac46ad2356d0cd80cdb066f033dc1a4e0d33034501a580d0011672a52152d108fc091e049f229bc153c8a36145f04006a5622a280a428a464288826f91094124608008932454f229ec127c88ef0248ab4d5e40429eaa424100112649f1843562356d1abc866c066f019c419ee068206bb01a001afe067008b39522111fe047e040b224f9a9088a8a028f06e190c988cb30c89093244933521114f64a823e3086ac46ada19b019bc0d3306bf9d9d9369092682dc547786d5241d56adcf1602bea7d6e0890f68aa8e02eca1764844808172363c1b1c06ec038301c71da6c307c167604480811a363c1b1c06ec0383408a85d923ffc1054099b026702678133e0e73075501df81e160f0e43c503c681036041005e702f4ca88e8606288301e050b700b3b2a14a2aac0aac32241127242844efd50ac19a4510603c0b50b9a85e8b3b2a14a296c1dee8b2f19cd04198a870ce3a7ac286b646b721ae10cd80cdb066f836181a6c3203237b3c3ca843076c452f02ceea14d44180b701e06a848855803350334ca20cf3aea84004c9185e5365a4910f0682648287a9dbc2ec90c928c3f065d82fb830e417e82f74100112648816423c0124511f4047e049f21184129e08a704ad22cad16fe05ca914f0ebf050f53bd8477895a82248eea823f24ff846fa23793bb0b1f77fe90fff048d14f6d165c059c07cd26308111e098f19c721ad90cd83fb5050f14fb0a7dcc5fb69f1a9f387ff8ffc47a7c24c91ffe094f049f34f901e9e8a7b29dc3fd6919921b690db88d8a036481b101c6c0dda1d9abd70a9e40297808922f0b050f0237d11bcd3d0024c224bd803c5c4e0db486dc46c501b240d880e3607070ecd5ffa515511b7c8d8f06c70a5964c14459e95ec3ffca20c3e3e62faa5d60a700c5b3c090c7ba6cb06900347107483b62223a8adc11822accf0611b1e0daf06d981be00e040704038901c502158891a29b681e050c92bca25df5a18187aa685b203c234dcca70650e80657a2ebd18be0e2f438c30c111b1406c60639036ec1bce0df7072301bc41cbe3e4829c52282d0a84050644a72234e89554dbd127e0ef2429d0445c0ad8047c591b0649464d01730a6d80c6f05d7238bd1b140de70723030fc15d60b5f4245225cc097490a61caec61746c501710f27c25390a88a95e183eefae0c7005411495516f06ad2279819b6069013ff52b6421914ae0a6ba87aa07ab14418a5763d6a08008cd229ab210281dfc5106295d878082ec34d410bc407c4288314aec3e541761a69485e003e094418a5761f220890517229a114d15a6861eeaa20c52681f170b3a66010b0aa67904004204513b820021024a20c3afa139c533443a083dc9111c060a03b822d9d997d44180e880ebe0447042690ee486c446c5a363914b40d8a03630363c0de00dfa0717839781b940dbe06ef0396878308b2f046b94b747aa68b661f0234bd10a140a9a02a403cdd0f24c6fb07a52f774a5fc86be46bf235fd0d82866c066d833780ce20682035b035d81a940d57033701a0460fcf6f67f0c86c246c3219b019b60cfe033e145d50b980a86a16f106c0c7c86308671cd0e419cd01ad91adc86b843360336c19be0689068d8347c0d7c0d4706c3034d8a5bcc6fb286e8f4aa9278f37830407c610d588d5b4357235790cd80cde066f819c419ee0d0f0693834cc0d6c06c20340035fc1a4c067008b394af40f8cd2be2918813d00c4887924617148b83c9a27de0a90fe1a16cc32fa12550b3b14a824a99e0c43bfca20cc892a5628eff288301e051676f28a0800d2ab420503bf8a20c45fd0f01040042ec345c0a2e4528f455b02adc0f540f7f07c303dc919a4060a29482296816ce5294428501e690f20d0a303dd22ccd404cc1e50f208b331d0c87baa24a87708669144180f900744075f01f281eb45210292703cdd14ae09ce293981dc9892ac863430307c617432486043562356d1f168b2e0336033780d6c0d7fa2d352674f8c21ab11ab6866c066f01ad81afe526807c5a2cbe8b4c2ce9d364f54d7c38106c0c7c8422c7c088c4a551d81ad91adc86b843360336c19be0689068d8347c0d5806be06a3836181a6c524f21838f8b9ec7bda184fd0ea61a2e68a5a04e702cbc0f24d22a4303018203e30b99843562356d0d5c8d8f03360337819be06fe072d0343c1a4e0d33036101a001afe0d2608b3948b8153cc69ba2eb0a8a2183076fc257a9b521764bd5359c72ce6820cc3e04435b235b90d70866c066d8337c0d3006be06c3034d8a422853c21830f5ad1e948d8f02708e6617cdaa82e7f022a7a1764850a050b02a6815160548054b03cdd753087925d0d945cda3183d535f0222d9898a68b2f174b147d08f1e86c44365236281b2c0dd6071d0afb427954668a39086be46bf235fd0d82866c066d833780ce20682035b035d80d14069606a50355c0cdc068102ec218890c300bc745fb947491b1e0dbe06e581bf81c640730237d8c1f87b7a3d2a08008d8e1505adea009c204e207a5220ad0c6804168dff51bc46c7836f81b9606fe071911bec1e94864c46190316c7bfa188a1b1c06ec0324a19310cb00c32062d832bd0b98062246b7235bd50a28cdb066f02dfc1b0c06bc05d5a321d1c5e87184719a31981b1406c6036491e091b7606f1039081b5818762cf18e130bb2472ba1cb11cb48d8a03630363c0da80dd6037a036380e3847120b20471d830307c61733086ac46ada1ab91b1e066c066f0337c1c640e5a06878349c1aec06c206bf83498a2eabdc2032621f197c087d267b8819263e924bc6a2981dca0ab451061ee70aeea2cf0d1b468f219b019be06b60360085a8312545945d942ec98bfa8abb02af0a97cabe4285c0b3404c28b7b0b0a928d09aa0459b4f28477bc8082ec345310bc0078903e083ed8538ed106030301f2193e2b99846c7836f88abf18020800d1444205013281dfc0f171841944183c054448a274855a077f8e86c610607ba47b922ccd843544183a242ec9a25284ce04cf02f4c2b5486ec46ed2363c0d9206dc024c211e820282a1e454351059a790ef2a893b441a87a4a71d610606061ccc2363c1b560dbe06e5837781bd406fe071701c90a20c07926856a2a180a8438ab54f0288f45cfc2ec90c9285ec05ed018a40c540c56062b83a781f0e0bcb02f4459f8577509e85d921338133c04100ad5237591bb48d8a036481b601b760de7036e02829625ca2370463848c952f9e989223318691b1e06f1437601b1809dc8daa06fd811b10a082ace0c928b8702e21185c657c1ab11ab6866c066f01ad81afe106d671d338e435b235b90d70866c066d8337c1a0c0688034a036181a6c3f80049922a7978be8a7b049f3189d0c9888ef02e0028d818bc095a62fc851684f589df8324a196018640caf431121730175685c404a722598118f27961264c47c44b30231c127c897b4477823e8248c4021663f313215668a7304a72231ca13e846c422b013e07fb0958a09e50b3a198288051b31c2959649cb22cbbcc10010bb08fff063d833480c14505f426502658132e04cc04cd039bc1ce40ea603aa01df01df40efe078501e191e1e0788078b03c5c177c04c9283703b5d14b40b67283aa14240a140a8b02a40c16d1de687784cb80cbd2626428780ef0b05b45570cbd0989818481de7091a28348166094580a5790d10509028502a58111c0ef343bc22978302ecc4c02d8449582ec23ffca082862606270313c192c074e074f83b480ed4078c07b781f101f5c0fb707d9b41141ddc84c828238e8990b60502e505d0a17059b4a2b852d02d9c686404c97aa70fff2816218441d340ecf03c483da80f820fab07db01f61a0684f171dd7091a02640232c744c85b01416328d48927180e1ffe4f17278d13c749e40d024425213c58765c19251ffe4f9b45bd02dec0b7c0cae03a401d241e160f7b07d521f581f5e0c9e03290132011963a2642d8016c40fa0859827d301f31143c0bb267eb214281e768794444702978893e0bab455302aa89fd286c446c5a36280d8c06da06eb01c000e200e4a07038389c1c9c092f4487012189fd685e4089d3101e455418f015d62d6a209286da46db21b711b1406c603648379c1c6c0e46037881c841bb42cf124c02b56c7c90082b446340438c61029785608338e435b235b90d70866c066d8337c111c0cf6068d8347c0d6406be06c3034d8893e2eac45d5a2aa814ae4fab436d236d90db88d8a036301b240d880d9b0377038d80de2072106ed0b3c49f5c462f7e5709fa027a113b83ca424bd121c0f4e618312d95feb42ce817548e2f4719236281b1e06c406db8a9f420928aab63eb0fff278b03ec80fb4074a074b03c381ecc0f7e278a0e899131e05b002d881f451ffe0c3f050f0223814bc223d178590af14a1006da46db236dd1b1406c606c78366c1b7606e4037701b881c36059827b921428489acf2e0f3d040047ff93cc00f3cc545187e13d0516141171435b219b00d4206a4035602c1c9eba8aaa054f89964129c890a9eab4f5904a7211e8171cd2660800893f048513d109ea288b7101eaa8142ca417611764846c44bda22b80b94082b4593294b415b40bc74218a2f79cccc2a9848308658237f0fff061f83e697ac286b646b7219b019b60d1b068f81a901aac06be06a38167811bcc9e711bf0c3f0b93216799e4e046c4463927ad129c8aaa4cb308ae045901160105689e704a72150968d43ffc1dd487749e2d0fff03d893c583d943ffc1d8e4f161d9508cb8bf54a6f4264cf13850bc6118324b3b610a6005340535014d81cfc074003ad03adc0efc07ac07b581ee009420946064f832981dbe8b73186c8232c707c85b103d8222381764ceda4557016608a5c850a0799a3c7d5a344ee243622362d0d948d8a0363036581bac06f0037a038e859ea89ab132b84fa8824a20ad1b6c907559c50dd6037801c8059e213ea14bc4527597b0bb24324b30e50a12050a050b0285c15340a8b02a402a589d724ea942f602f680c52062a062b0315c1d3c0750076b03db8179605e80777ae0f91e5e888e02d80297a2cf42ec90c928bd605eb8185018540616074d81da017940bcf03bb2e0f9111c05b0052f2dc885d9219259cae8abb02af02afc1d0e075e07ab0179817a407715d1323cd90f2285b0052f0223887bead73253c939709ce68b8605c3817101eec8caf4543017309cf24e85111ba2539118e090a30110dbb436f236f91b1406c606c781b681c4e2a14589722d6909b0f2761a56869643360336c0d840d7e7b850c3f05d5a173017342a1604a7236ed1b1406da06eb01c400e3c049845a3a184008ec062c02792134014648d27433601afa5464395d0e5c8d8a06cb01b6a53e529c49c984e4e272811bd80e6c07519c45044a0735ce22839c03a9e7114239c08e808eb040d0207c0ea48eaf43ab2dc99707ccba6452f01b691b6c8db742d882ce81b1406c606c783b191c0c0e26072b81cc80e020711072f81bf820104e29454f866390b9828648a8d06494559a2a18195e8b871297815b02d242ec99c2884ce073982f3817a6076c5ea9a2978111c05b10ad52a85195ac1e121764cdff444d81138113c0e6e439e239d914bc088e023621b511b548dab46c501b181b1e0de7071b01bc40dd8bafa7aa685b126eda10c8111c109a476f03b6d1db4a024591c21b111b1c86ca459702ce811ae0d8a06c7836581dcc86f0072d038e82010483c45538ed6d09d8461a5eee830b80c4486b643360335e6475180c1dbc0edb476d2809198a48aae02a802a9c76b6ba1b02cc03b9998a6ccd0266e936f919ae866e4338219b019bc067106bb01b081afe0d5e1ee3a5692660d32d115e6057a174b017611764ccff43160316c18fc062e05e3a2fdc9af44da302f7238d90e388e3a46c50363c1b2c06d40370838bc1b7c06ca992709ab26cd21b111b140e2f05d5a17306a88861a2b450c3f26c6217306a88861a1101b1c0c1cbc882b46c501388118c0de707233fab85d5a38bd0e308e3346c501b180d920dbb037201bc40dac4c9604a7222bc69e4846c48038281e672c100112648bb24324a2dfc170e05c402e80d5110c9886be46bf21b050cd80cdb033881a080d2c0d6603408f16017fc8816426c01058105e082e020c0cf0112b4051646c5024f90a380dae06eb0259808f8094e623e23ee90dbc8d8f07e321b181b1c071c03f221bd0105685ee4463026ac141e87de44efa331c1f9c8beb03f0a3f491f7c8ffe07eb21ff81fb48ffb07ef23fe80ff80ff703fd03fc81fde07f607f503f9c0fe007ee03f601fa80fd04d1207dda217c1f7e87f147f301fd11fbe0feb47ed83fb91fae07f847e983fcd1f9e0ff607e581f811f8e096f03f107dc849923f290fcc0fcf47e383f4d0fc40fd743ee23f6d12de0fdf43f021fc91fec07f447f983fad0ff03fba0bb0cce8431a02f1d0c304cf745bf8a144311533c90d948d96071d13190311533a51c6c871c46c50363c0da806e10717836fa649d3192673c9a2661e417610c68b4b21c5e871846c501b181b760de703710fa24507c395d0e588e5a4397236280d8c0d8f06cb01b500dc20e2f06e50363a64dc349d0d288d2a43360336c19bc06ac035f035dc1b0e3f8646c7836380e384ca502ec22ec9257a0c874633018d0178e864c45ef019600bdcb544461dc782a6542363c1b560dbe06e30372c1c640e5a2647a38e91b2c06ca99350d8e038e1323d1cae872c4397236280d8c0d96036a01b841c5e0dca03701324d0b8805d004a72231c12f6c78308d90bab45cd02539115e66fe5d2c05d8663aa316c18fc062e05e3a15b899080af748df069e820021588102ca69544dd01ac91ace86b443360337819be06b606a5834bc69e8b626080085d86632018890c300bc7431a015b8190e8d7646bd219b019be06b2035009a542b182bde0bb08bb246b7235bd237e8cdb066f019601b0c06bc1aa22321d18cc063423c122f1d18769aca96c66b5298980598242187e942ae61f153f630aa60555019a820108e574396239697c040d8a03630363c1bac06f0039001bd01b1ce0460800bc58169b0816a60001cd80ea20eef073703b780eec076c03a901dc494e23d5342d8880910b30431f260283b9931840a1e26059287d149e3b5b55820ce390d6c8d6e435c219b019b60cdf067b0346c1a3e06b2035f036181a6c430625b28ff5921348d8e46c78fe05fc3440211cb48d8f06c70426814aefb52167430a6050f042686ac0f82a97484b5c44138105008e008e7023a023a811d60e6a075b01da01dac081a02cc02ec916e64a7042d883b19863e4ba6459d01d8520d818c20c7c8ce3956084411035b235b90d70866c066d8337c14bc372644470287819ec0689068d8347c0d5806b2035f036181a6c06da46db236dd0db88d8a03630363c0d920dee072b81c040e2206fe06ed0402014ae4bb407592b2541d5e89e61ebc218b018fc0b4b633a217e82b652ec4860c4b651d5f43061fc321526350419250db48db7482ba36281b1e05cc072ba05e852f0223a30841048104c044a044d81138113c0e6b073f83a6c0ea0059805b9929c10b620e8f65c72156020108e5746c501b50111c11b217648a1e25b222ce80e8c98c219c72ac100d6c8d6e435c219b019b60cdf067b0346c1a3e06b2035f036181a6c0a5e0447011b10da88daa46d5a36280d8c0d8f06f3838d80de20db703760c4b9121c0e7b429510c185d80c4ca1265046e4324a1b510dac8d8a03648395c1c66ecd2963e4b2525ab12cb51d740f5696ab0598863d0bb26596a1578157e0bdb03e101038082205e605e911844744c85b021efa2978187e0a1e0447129e494f6102e46c7836dc0dd006ea0376038f85428a2374497a18400dc0890e02792365809cc89af43970b5cc31767ec60b304a7042d802ec914bc4543426701e2885642ec90bd80bda05b98223811970bde17648649459712880961085ec05ed018a40c540c56062b83b4c1edc0bcb02f410c7c707c85b0044702978143d167e155c05588b3f4af32575a2ab820108ba7072ba1cb97aa68d8a06cb016c40db406e0257b22ec915760abf02f348b1a24ea1e11111c88de17648bd605eb83b380f68431f1c1f216c22a1d2b9d1df60f5605b9c54385d932b45133604ce075382f3817a6431f1c1f216c00b620784452f02878111c04ee550a237691b1e06c906df01b7111bc2ec994e48abb02af02afc082205e605e9129cd0b6043df459d03dd9671c86b646b7219b019b606be06c302978143c088e253c929ec952c89fa2555236ed0dbc8dbe46c501b181b1e06da06e98a851125e890e09cd0c3f111ba1b691b6c86dc46c501b180d920dd2071301c441bb40e3f0308013c509cc890e05af22d6d0ba1119a1e6c87916543a1508150c4a8c436d236281b7623fb91730649511ba1b811b2c072e7b8906494559a29b80a743dc20cc7232bd1b1e072e46db836580dc088de1bf4ca770dfd0e2f4719236281b1e0dbb06dba23785b9bd53a2a1a16c01196e0fa1d7c074403b921f241d7e078107b983e581eb60e8a07ad01320949e8a17252a056d494b60a57244fa16c251c42cb88c328432052f0a71d14ae05b0913f1008472d2363c1b1c17e37aad0a1e251e12901155c1008472ba39690e5c8d8a06c7836580db40d8e03700a9f5e5fc2978913885b0044730818597128c90b604a35052f0a71d5504f0622010bd5655410e5a84470f4c0201007925e972d371b31c16c22a0d288c190c8d76435e25a110cd80cde021c449a82d802d9c8a863bba8a841d120c1445fa1c1f216c00b62462822a18809190a63c18591c0363c7c14106c158203b99671c98c2133201ad91adc86b843360336c19be0cf6068d8347c0d300d56035601ac81ae606be0358036181a6d1a621bf486fe46c50363c0d880e36037604269eb8416e22fed218e432d24f03e741670f22431982cd225ee5a22282a118c08c70415b25fc4a741140116ef89e8c4e88fa12f70fff24c08f9a82cd0130a2ddc3ffc14bc0a5b077523d3d16ccc8421ffe49c307752287893963fb512840f03d1c148e0e46c501b241b7606dc69e706c446c501b687f6a092f600f049886cb038e9d9ac3ffc165e338e48360ce68318406b646b721ae10cd80cdb066f8346c1a3e06ac035f0351c1b0c0d36050f126b114b632041e9f0bb258352363c1b560dbe046f222dc933086c44365236281b2c0dd60705038e8766a04f242c122c190bf494ae1ffe172603cf2f63c1e9ec985471b236281c14498a02c022b9c105696301e5505680415a1188129c894f8ab33b351eb82c7dd8b94155a4bed25664be41431c46c2e3811ee9672155f25ea617c497758352363c1b7ce60e60d48d8f06d592531929086ca46c5036581bac0e0a071d02ec9766a0b0642c1213c50accecda22ce8b66067f219b01aec06464645a319cd30c2d982288294b59a42f008ae4c2aac0aac494e436221b291b140d960705038e8766a0acb160d312146c7836ac1b7c08de58a9a61e846f2ced130f52505094d248a160c858242b3252ba49fa2abd8a1524f461ecc4d20ab0c50a1764864947ff8185018560cab032b03ec962bc492d92570de7437a236280d8c06de806f055866cd09af13bf0b86869f06c4510b824bd0930bfda42ac401e85d522ac82ea524610ebc07ac0224115a977e08ab20abd317d8224875182248edf8324b23b914d40536075b81df8128c0ca602648c8bc143c338b45570c1a91b1e0da706d5838b81c64261e446f222b891f28d8a070502e1815960baa42c02ce00818c232a0d880e362478220ad766a0e0f442d836581bb613c60d880e36613b0bb26463a266c099c0eaa040d82f38170c0acb02241237d15640556055787ecd8becc4811b1e0daf037601925143c04ee455702978175e8e2f438c236280d8c0708070b01c840b0835285111255f41977232216ae25ee08f84d0a918848c30264b134a461213259a9cc29d1564317d46c783639832c19251c640e5a1f0310b0824c236d90d8c071107258169116968b870c65066a080422e981cae8d8a0388039280c642d1e19a6066a61f50bab4717a36281b7606e478690aae3b750649516bc86aa44d321d891363f2f7aa70a5e0ea50bb2643e2105011ce0474047581d500ea4c876075fa2ddc125c86da46db236280d8c0e26071b01c44166448770645a191918cc2233031602d2d159e0ec6526285eea43a0f54d90ea487605b98772859918f9859b3c768577486c820021761132c09970266026681dfc48681daf3d5345bb9f7986c70c195eb7c2978c0bc10014044176208920b77538f060a242a22ddc3c94f0617aaa0d8f06db81ba80dd8071c1ccc0c4b9093084f15eb84547a2fe8792a2a111bd50a12050a050b02a6c0a90060a1ea9a2d9c908cc84464228eee876d3124d4e3d20fd9080483e58208eeb9820875198208edba3ee210c817648b3a084d2223811ae08d6077321b111b168d8e436523b781b1406c606c7836581bac06f006fd038bc1cbc0dca037a036f81cb446fb071d01db9900e481645ef018600ac205ee44e30277909a0062e8f790bb263f4817b9901605d844d58277909b047e742b7018d05ff41ac91acc866c066d97a182ec22ec913b609d723f311fa40bdc85f405f511869564c178d1848af77416fe0bc75428815b80c448c321ef0846f50c98866c06bf21a7819b60af746a501619296c176117ee3ddd178f0bb24324a2f780c3005ee45ff8283d150c0caf432c3aca94e383b7816740ee663daa2f780c300561031711f108f1e9dcc63e3a363c0dd83ee8426802f9d0d608cdb06b7062287338e2ad0b98ad360d888d8e46c50363c1bac0e5a1f742134017ce8d5f4358a19b019bc06be06c3bdc782ec22ec98f2286c446c5a36390d948d8a03630363c1b2c0dd606fd038bc1b940dbe072d11bec1c74076e5eee82f1d17ee056e031a017b9135604ee426c02ff90d648d6643360336c0d840d7e7f0d478f5630477ca37ea80ec1b1e0dcb07190e2ad0b98447c45d5a231c08d8c47a422b47428324a32bd8d8a85cc054309a28717d1d850cd806b623a0a188915e60c2e061911dad1b1e0e671c55b1d3d0b980a8604d584430ee64176125e20bc745fb8a82d09b004e103b7218d0732a19320bb08bb2434481ab00d640bc745fb815b83b9885f602fa11d3d1b1e2a0b5bd40138417fc86340edd0dab06df0372c0de40e321c55b18710b98046a022b111f11756c47a4244082b82ec21a780d6c06c20311230c88e568d8f06df038c81cb438ab5ee1235f97bba3de1066d82f1d1a94056e1296a161857bc10010bb092f105e3a2fdc0adc2a0b457ba13840ac4076e440b2193173289a561cae872c4397236280d8c0d96036a01bc00de806e02384a2ec9227489c605ff826a8105688c6186e227ac23642ec93b98aa0b42fb01388550118720a742b2656adb0c48398c205911fe291a1b1c109a40570a7f0559a5e34129c88c78c5b088e8c07462e22a1918a00e6c0ede077583bb819a4060a08360f54d16740ee6450f063e43184266415820ce390d6c8d6e435c219b019b60cdf067b0346c1a3e069806ab01ab00d640d73035f01ac01b0c0d36234c2363c1b7c0dcb037f038c81cb446c04547819082f2c8649432c030c8195ec6990cb946a403b731aed0a923f690c990932635802a7914dc0ab342a0029fc129c8edb44a79192449f414f01566bd6b4bc6825390c98b07e2316a30c8116e3d7d542e9ca8a34d10c241db6c3060324a2a7914dc0ab3454325c38537175b82a4bdc785bfa42a8499236380dd806f8038201c500e38109a052b91a180edcc63242a3015247facbe7e4499812d22acc176117648a331eb8319b50a8c3fd65e21013b909a005f602f722fdc178e861802b082f9d18b45e5a0bb0bee8427722f7809b00bc757f98bfe8499319208c9c094e436f21b810d8c0d960723839980e5c4654049f3192913f413a64324a30fc0a78064c432c032bd0b980c76230f24278499319247fac84b804b70a175f06c24c9129e093e63248fdfc76dc14f952f410011ffe096605cd012240a80463a04bda22dc08c4082b420b02e5c542e205a0dcca9ed46cb031d80e680b5f45272443113cc82080edcc30921833fd68305462a85cd0122488f42eae863c0b677aa745430ea30932435b235bd0cd80cde067f033e8127c88ef092305cc02a0910c827e2cbf42364143827e43af81eb4f2621cae872e46c5036581c5e06e02a170b36863f06494473811d01d7e84984b17a55256fc686da42d8836281d8c8e5776653d56892b04c90d6b2950920021b698ac61b720992e926090259121b1cf5be0c150c160800841a09a907c9459b87ce9e868bb28324a329c0ca845ee62d2116f87cfc3cbd0800c5be07cfa286c8bb88a8e02a50153020da95f306bfa1b0519bc0671033701a042288f2128ba085b0052d117493e3086ac46af219b00ce2294577f9123208a23cd2a2d1af6490c0c1f1843562357962a2866c03388363c19de067003848385c228808d2422802b2c88fd16c08b721f18083604511e1d41ab11ab68d5e4336033780ce20cef0340019c22d2c2a380a94054c0836a57cc1afe86c1466f019c40cdc068108a23061859b83e59863e8876224c95b48797b165d165c459a22cc0f9f8599900a47cb42cca189d15d5161408cb061f90bdd16760f96463d818285fe285b103ea30af1447a06da46db21b711b1406c60364838980e02071106ed038fc0c2004f14279226a8880e082b45a3a21780ba016ba1f3e88cb862706da436e236280d9206c406ed0383809e2c0df5a230bb2455d815781ef607c207bb2f2787b9c36280d920e3606ed4552836221b291b140d9606eb038ea2a9424c919fc0d1b068f9132049f4261c1316253a1764a52c0ef784f2858321609084088661c1eb11f46cb020fc1bb613ca2076d48e15d62d6e1ffe0fb3211d45414305431e8324b12750a6005340535014d80eb40efa07b503dac1ede04a104a30327c194c0cd203050223814bc4523225103d795fe285b103d8256550dfca52546c7823d92cec1560863e383e42d881ec189708b0a0c610ac104cc8338e435b235b90d70866c066d8337c19ec0d1b068f835580d6406be06a3836181a6c0a572272236280d880d9b071b041251b6c8db7436e21b181b1e06c9037881c841b560dda1678913bc11be88de4228022dc7c4e0f334c0f8f1f878fa2ec959c404fa44fba20ad1356046a0243017b91394931a12648d9f036a01b681bac06f0039004125125e849856788362d0d9484860487023d80d8c0d9607a3236980de80e47071d10c188986c4c76184af9b1f4042799e3ac3ccd59de846a04fb8f1f85d92237d11bc88b64465213e9135605ee44e3013c57c90282e1ebc8b86059d0bab10b9444ad4362236280da808df44590f1f8824a36dd1b1e117146d581ad911bc866c045b81a840d489866170c44685203238bd59b838ca88ec088e1eab4496866bbe1083562356d88c2357a0c140a5e050f29c7953eb12351b168d8e4d6b21732240c192554fa86c446c726b591b140d8f046b81b841b7c0e5a21880caf83630363c11ac0dca083e836f81c650c46170e05d0120c22a7c4bdc2ec90c928611030a030ac1d9c078803da03edc17940bcf03270194418f7116e16140b8687a50bab45cd02d58129c847a0b49066c066f019c419de0680033843bc830510fd40f9caff142d883e99111c0c3f052f0bc2c447a42bc436d236d91b6e86dc46c501b181b1e06c906dd81b901ba40df7071301c980dc40dcf037d01c040e220e4b037f038c81bb40e3f0308110750b883a9404a72242817344424050f013c909e2c42744bb815004d62440809cd097b4559a451d01ec2a980ab00ba604bda237d407a841e09e54406455302aa80ab04413046f22ea90978094e502c879682e891036208414b1f07413c9880e06320b4d047a047b0897c129ca03d12f7043016bf04210ad90bab450f02e6809e484f144a7211e887f20ab34259255753bb004e20a890a731031026bd0842169a170c43e061f610c65155c0558059d088f462b70af216742a7d4362236391b140d8f0385038bc1b7c059145d521160a8550c847d3415680e840efe03d603dec0f8407bc4305016c5ea9c19257aac8caf54f18e5aa1d6a1818879c860a86c543ca444d8227c0c150e1e1764864961e222f5c1956065686330bb261dca2aec0abc07ac07bd90eec0c143dce2a9f0ec2166e159b15ff060a21d990ed561ec3e3a86e80f5b867b07815e1e0112585a411a14c9808ba61a30649618f10e4916f60749076383c281e1607b107bd03dec1f5607d607d703ebc0fa08bab4717a38c91b140d8f036201c18872843761f1d0b3714b2b16fa1c22226c113e0e6b0739039fc1d0c0e9a074f83a3d86ec0e8a456582cdc85fd0da90a60075a077d01df81eae07ac07b503dac1ede07b803d830dd01eb6c31f02d8ba26859b82ebd1c5e8e3246c50363c0d880e3603830a59585042ec98692434f21b110d6d1576055e1e500f7385d9219250c520c5607cb2c2a5166f06de1764c33d440d8104017a607815e1e02b2c21608d8f0382015d9dbbc2ec90c928614061581f25166ece3217648aee21a2a2f5e18cd0d0509940efe078bc33da19aa15681dfe0f87059d0e88186380d8f1995a36dc15563c7e09314326059d0e881175eb0a606c7838bd0e308db70389036280d8c0dbb070b01c85a4d418981da60f6e07db01f510b623c76707d3ca179310e9703a72be9859d0a9f549fa2ebe1764864945eb0185018560b3a69810b3a85ef06c91bcd153a17570649464d02e1c60ee8b9a04a7229d9299c29e87cd82a7a1674f82a0a8cc81216cee83e86008c8e45cd08890394c32390e50872946c50363c1b760e3204a7217105d7c2ec90c9286260314818a818ac0c57065383a781da60f1707b703e1c1f6c0bcb02f40326c0ca042b707cb30b1885b20a1e0811a363c0c140db71d1322d9c625c3bbe155c055803050e89916ce05b10777a1f51125ea3da578581b69173408de446fa36281c4c155d42170b5e850f100580c143a2645b3816c41dde87d4615da2ab8447a412620468d8f06c702978824c2bb880520eef60dca23e884044299470521c191b140d8f0369036ec1b560e322152104f5129c85582c7f093f214ea21686f0688da42ac012c05d7c557411b488df450d08caa13890a49143c102350260363c0e25019a8514897304bb02eb91c6686c9036b0287846f425391b7686de46df236280d8c0d8f06cf81b501c5e0db206c702eb9175ec274440b8217c10b4378342c0223690a1d06e2122c882b42d61535866782a9815540aae02ac0296884b28d8a036a01c4011bc88df5bc1825cc84b4094e436f21b181b4c0db206f781229672c232a12b7019a0d8806d806dd837480ddc0de706f7038981c8c423504a72253c848c082b4aae8237d1b5486c60388c0dd861f8216810bc37834525036a91ea686c6038881878808a172803d0a29e8846c30a91f3f0b2f54cd040044992259812e60976046f236a91b5686c606c781bc40e220721037610859108c0488048781f511ea68b660b2e2f11c1aec866c066b833f8102c9167049f223b8493420ad81bec20e03ea2245d16cc33961d8287a185ad212240afc30a9061f818701696ad5b041f8279c09dcacef09cd060620f1a2ab80ab041f7449f825cc827a08de607910525989d07b11c14870646c50363c0d8806d206dd836ac2e4c5c026f06232a81e441490415a1b112c3e0d8a06e703758135e13ca839c893f20e78160910be41d846c501b501c5e0baf425841d0836c05574122c85ac05d7238cd0d9206d6050f08df9ff00706a0e62287a09ec2c190b04885f20e0236281c5e0bae44bb016b0129c8916496686de8362036ec1c0c082b44a730314107c443e143d06da0b1c22da669e1c46831a86c446c5a36391b1406c606c781b501c140e2f06f78381c1c4e0dbe0811a237911be8ccf055302ab814960f53504110675115e3cbe2e9a094e43d0a11880978050a02d702ea90fa8857605b3016010b04858e03030ed147cfc30fc81aa8ccf055302aa8155c0a5a2098904f482ac082b6079105801f3ec16d436a236281b7606e406f3837b81c8c203d04a72292c0c3c097b602282e681ea687d445b33b45846f21188085c08c604a721e850dbc850a03630389c16bc319445b307d4a0ab82379449a203d442d836281b9c0dd604d784ee98960daa840b90515159c08ae02c02237d0da88d8a06dd838181c4c094e52038576830302c19107c0421404d0c3f205e236a90d8c06f10390818705ab63cbe1c148e0b4383236280d8c0d8f0388836ac11bc88df501ea20fa036c24fc129e411d470521c191b140d8f0369036ec1c4c0e2b06d5838c82e4c08de446fa2329085c04b005af401f8499303b01056c0f220868237911be88c6022c01e851f3e8b2f028506308127c853e54cd06d446d521b591b1406c60364837b81c4c0e2b0388838cc14960f535854901990b880f9f423b02ea9818c0b5e03ea22d9809023c47190822a68493418180b04842e021802379258a13c6187e08ab046fa1b511b548d8a036301c200de207110390903680c39036e160c842109e5056802e20b47a06bc06685c582b380b085602107e04fc1e5f102346c7836bc0dd806f8038201c180e24071420420334814b4408b204b1020a05dc2b9c5cfc1b510dac8d8a0364836ec1c66094e45d722e6a021458c0797cc2a41f3ec0a8046f2237d8168856880db082b501ea216c08c408c606c50149809dc894e4b16a367c09f022da187e06d4436b236280d920dbb06f3839181c66094e430f02eb9173404bc04bd01f5180844081671b0b6603ea216b916bc8ae705cd020ad0ad00b4b5026020ec821c1818160c85824278a13c90860042110570a4f02a8408090264066a022882ba036236ed1b1406d4046f2237d7fe886060669101cc760a07a14d6a0f2f85b301f5116bc8ae702bf020ad10762d2e806e8d8a06f3839188072406542e22071861f825390c3c4040436b21b241c660bae42e502e68097807d46021020ad808a30a907cfb011d0c0c0582456d0296c16cc1f1847a9a356909020c6a066d8353c2d54334816ccce360a1407a142710a0f840b815d8a9ac237911bea03d425e01188107c05ae61cf204c201a894e836a038bc810500b91c6686c9036b0237911be883b407b0bae45cd011f1102e042061cf091a052f0ffbd199e0aa602ac10035802c0498600f315c85cf8baa8362236391b140d8f036a036f811bcbd3311bf06da46dba36281b1e0dab046f2237d6f0609732abb092f436d236dd0db88d8a06c781b240d880dbb06f7036ac1c1c315b052585c9811bc88df47cfa3d4d0f428b2f0295014287fe886067fe30b0642c1220f98a2c63e47ac0ed167fda0a1e41653fda1ff0812617fbc0498450f05c4d409806d644a721b2412ec76ae1b6e8d8f050f102386dda36280da80a1e2e2706c44848b1268362036ed4bf4ce39165e18f9105601ad91adc8d6f435c284183184266403360336c19bc0cdf034881ab01ae606be033d01a500d600d86069b028787f06855605570fe150b603fb55fd9a29783ba43ffc14bc3baa7b440a5e076da1dc976b6a024452d8fea88dfc1878507c1001126485d845d9230c80a700c5b032e2fe19190e85c006c7831980c68093e46d981bb00e28071c05e3a259817bc056102f722f9d138c04d004d38277d102c8601042302b7809140af75eab8b5f872d3dc79da2bb5a82860f3b9fb90fe0054f414e0bcb414e08dec2ec90edc8a7f02708f5ad1b1e0d8e03760e65d09dc85f60ee6231dccc5412f80a923f331fafad5b50b623e0e1f8a85e5918640c5b04992321d0cb8863642e0024f912d404b450bb0fff1f9d2fd611f548f8e5f7a22ced75543ffc7e760f8f43cf2fd40671a07d152843f4682002f5803b7e064c5428a316c2dfc85c00517a20dc47943ffc139c3b351f8a83d3d09c2090e0278a24bd1bb486c90db93d5661030fff077523b6d0ee80772459d87f518b0416c0671a356d1f9722dccfbcc3ffc1f1e8b6b0fa30fff07d523ced0ee88f4e4270829fc7e4085b005b78ce343e84fc3915dc339742d881f41121c312e5deca1b691b140deb0a210fff1da2a16c07ddabf0747d52fc2c1f1cbef4459db12284992fb88127c84a850a33d604577016c47e04bed461030fff061f81f450f3caf0b111e841250db48db746c50363c1b760e1b02cf17268324a3ffc16f40b7b07d523e3916762eaa1ffe0eea43ba0f6887dce1dca2274d22e1264bee2049f212a0509446f60800893244b5012d012ce0b2b542e82bbc5fe68ade127621860102c8c7e7bc50aa6055502ab80ab010084669819a87aac3e12072ba1cb11cb48e5b4397236280d8c0d8f0364836580da806da0370837580de0072006e501bd01c8e0d8e038e0377c0dc03e3f45d30174416ce0ede077703bac20d83e4602d88809116742cf107732ac103184338e533201ad91adc86b843360336c19be0676067b0346c1a3e0d56035901af81b0c0d361f3aa15180a923e83076dae23560323e4804f38283908d408c7046302539105688f7096509325f3b01db97cfc84b420e90932449f212a0237e8c32032e231f8540272a27ce42eca7cd00a9e5f363e6a9eb82f10809dc85f602f721800cc5424c954bc643a1db6b0191db50fff05450f9700edc8a7a1e2fa29ec39508b9702b70a1754d2a118612648fff1eb82f9207c940edb429f024f90c988b9704a7817001864065c44a7272a10912239f50bb30190270912e85d9230fde7042d9c1dd618c20aa78821820d81079792b354d046f2237d116e045005b383b781dccbe0c477703bac22e298c21332016c40d6c8d6e43360336c1a360d1f06ab01af81a8e1074449923ffc0a7c093e432622e5c0b800c320595a2bbc58bc2cb87c2e8558080421661e97c1660143c0b2f1d360f8b8b7f064c9eab02d9c3a8c1a002a9ef1d254d8ce3a0c6ca76a3e0e31821db706494fd28d37066568bae45c5156985b382d983e342ce8fea429e852342ab8201095994d4504004499217610d6c8d6e46b7aa1450cd80cdb066f0170019ae0cfe0342035580d6006bc049f2c1f8190e847e04b9218d0117c0bc7440b22b1c134e2f9e0c98b07e46bf2336c6abc1ab11ab6866c066f01b081afef71e0bb08c8748df818d05afa19320bb08bb24311230b80c300bc745fb817b9159e09ab03188bf68324a38c87b840caf432c064c82e60193117568c32062d96e78200224c90bb086494311230b80c300bc7431a0321d0c582b260657a173017568b7f02e20253912cc093e447782569114e0b0e040b22ca9109e2c9a1676f67e13cc24547af13d9b46c7839682010a5d617648d8e038301c70766a0582458322b3c0ad0c256410c106c08a23c958200224c90bb08a7a054f227982a9009ff427f2205908c004dc049f22f1d09580957030c02b1c58bc24c91514053e049f2c1a0326424c9190ebd734545014f9e2e417612a90339b09fd2a4909e506ec038e06099766aa9261b7c06fe0719039681566978d053702539153c896614fd26b318970fff130e8ce390b6886b64635019b0190e86be257b05ca75150aae738f0d8e57ecbc7b9df4a333c154c0aaa05570156020108cd303350395d0e588e5a4397236280d8c0d8f06cb01b681bac06f0070501c800de80e2706c701c700dc03d2d459702cc879ea3cec7a65095b409b109a185d8e8986a9a0b2f1f1705d85e9023138189e078c03e2032190d788cde06b789b5c744c3a490f95040044992f42d08e204720473024ec1d4e0eba03b30100853a8bd0f450b8f4402fc61d460984f072744c29501d7d09aa04d5a6609e8321e240f8208cb1d133a959e7a21428142e3cf51e7c8e83c1e6e878103c9242683e0eb019459d2cf185770f3d9644856aa60caf37e79e02eca1764bcdb1e6f0f3b51576055e1d133b7b9e752e8986448c3ea21343ce4448d0e898797e8b3b630b3ce11d130f37c3b94296910142ffc30f42ced85dc3bec1eac3a2675333cd3477d83d585fc60ede42610296878daf08a799ef26214b412321e198c4a82190f2dc797a3c591e508f2fd2b543cc5077322cdd84ec956847ce3177459b83d2d4cb43e5e0f022cd90ee50bb2455d815781eecbc9e10c38f739642041b031f211440b028c3e879323cab130a03b690ee4a6a21db70bb242af02afc77e085d1052b8322d671a0c665af51fb37831106c20f30f76422482cdd883423e818cc04e1052307a498703c6b9e470821858c40468445d022ec2d7e0400466b833f9e40c10010a9c106d483601af90d82866c0338833bc0d020468445d022ec780a205a1a1e0d272ce30b8614fa26e385d7c1b112c74931e46c5025d92ab43349048c14f84ffc10010cf006800234222e8102ca64c780b0d3358a23c2d8200224c921161128022f0233d114c0452049f2c37d0a7c084a40a90932454f229ec127c864c42e0268588361144935d84008200224c9788e092a424a223fc08fc08164477024f919fc866c06bb0322d0c8c863434c3067e4338835ec1916bc060c8d0400426c0271c0a00882b445faa0483c0a2cdc783441b0786a866c067786309830c33f9dfec25ec4a7435bd1ae48cde0338833e819e6f0921a66869a469b219b019bc0cdf066b833e819e404945e10092a8499214c8b044100111a48468441994ae852d045c04934363c1b1cf0420dfc0e32085822eb90c92b0624876a1998bdccc1958354ecd58b9436380dd80706038e0ab981056bb3519c784f0831a1cd58499224f916644166080089324254823b8295c233a410cc186080089324677833dc11a48468449521251095208330213025ac83dc2ec91576055e02c00f7382860f368aff89de828637c685d92232c744c3b9c4267026781d4e0efb03c481e300f028b3b1ded2de111234c7a2139cef5e125e954b0a49040059120287819a4224e4fd28363c0dd815aa42a80297814b6076c477ba76e9760a1b9803bd2eebd15340a8b193daecf9109404241d898eee80c8c9a0f19170d7646bda19b00ce20d2b033f0ec511034893511640daa483a89f38324ac8401e0cb0d80fef8282914168caf44638332c0c988bae462d838bd0c8c8d8a0c7ca36ec545c253a1264bb80449d83ae80ecc0ed2075f22cec772207514447b186848d0a654771a8a4f74510a1e02240e8a1449c8d8f06c701bb00e0c071c0edd2ecd409a03b480b050bb25d228ed811576055e152f83dcd143c04482af9088f02c0255f11c148e0b4383238391556050e06c501b181b1e06c906dd8395c0da00dab0719042c10db80bae424c22578ac9cebc1149e0aab1d98a2ceddab4296c3b74ed61165e880a1e96852e1dcd044805d9289391b1e0d8e037601c180e383b350583216097690842102fd30959d9e0277d086020ae671c8b2f0c7c81ad940e486464336399a820021060af2c2ec9766a0b0642c12277d15a40c0b0bdd244017650baf45d722e1cab4c3d680f900cd21d820100114bc0a5b03b923d29756c1dba4dcc0ec141e6eba985d7f2c84108300a8b02a40205911fe084a1d868ec5440280baf45bfa6fd8597179f851309268356235690cd80cdb0d9a01a5910341ad91ade866c066f034ac0d780a3f451386468285319482190ebf81e6e850a04470549c3b94297814b6077247a52c9ed64580a9a08b3a9b3c642018c243e323e2d165cccca74943a8742848142815340a9b02a40e9241eb407c8079ba1e495f203a464324adda04012ba9845970c9ed756c3abb46c7836ac1b7c06f206f501bf81cb43ac90657a66390cb0053a02a102539546a8c2e08df86228324a3268150c0ab3453982539612288c705bf811b14dfa89ee0dcc0df187a5436380dd80e3e1ccba4f79d5a419b92126d9460bb0baa505e3a100117ee2a0b426c0138809c2082b47a5210580c68081642b892df8200230fc17bc0618031701841227484d004d504c0d105688326f533a491eb50f3747c5a2869d0dce9243e4488f4209286da46c5036ec0dc8094e42a10231c1734e64a0800884704258b2b9d2483d680f900cd204e70287874d03a465d35880241e6eba6c07c5ace39671a0b2f035b235b94d6618f91332019b019b60646468f835581a8ee99e170cccb60864109a5d2bb34285972202820023ffc2a4eba581d2d85795108e084a0425814011656853e172f04004419020b858bc32ccbcb436391b1e30624876a2a18bdfc1ad91ade866c066f0335c0d58068c14a715d09d2422cedd1442968143c2c940ee505d846270313c0c500c9603e202ed80f948b3b1d142293c15563a34450b02a6c0a903a13190d3a2b421903348190c86bc466f035bc626e338e1f3d0cd206432c8b1d0e428780890c1b20bb08aee1d07a31380c500bb6743f0b3a62410a571d0b833488c3c297877742ce8614cc5da167408b269e30a16054d815204a548d77466d81a200d289b520bb08fff1cd4a18440c240c97074b83a680ecc0ecf03c483da80f820fab07db02ee80fb084c91cf3214240a140a9a054d82a580b3039f45cf539f397e40eeb8200218890d6c8d6f43360337819ae0cfa069faa7b88ad2335d0cd806b665ff39d30ae88295c68900eeb452f0e75120108e57472d21cb91b140d8f06cb01b681b1c06e0153eacd9844739aa8669055190d6c866c066b8e7010864115a0775a287814bc39aa48042395d1cb4872e46c50363c1b2cbfd61e56850e1cdca223814bc39aa5cdb90088775a2968eedc395d1cb4872e46c50363c1b2c06da06c701b8021340a57166c8549c775c16610ae43ffc707c0fb203ed01d281d2c0eca076583c380f640f6607bf03ea873220cd26a4b0634395109ca0bdd0d8e037601c71c46c2ff91afc8cdb1acd090a12f70fff02848142815340a9b054b01e791e54b8b71cc0a10c8111c339d1b708eea8263013104a742ec972cc855202aa013180988094e46dda1b791b7cabf606c501b181b1e0dd6037801bd01b1c071c180cae2350be81dcc430102ffc227484f614170fff1c5922c281164392b455302aa872a286c446c7236281b1e06d40370836f808d888c704a72df901dd48b8e4a670c3f1c9e011b1540606d446d5236ad40768d8a03630363c1bce0e36037881bb01c7c36fa580ca995c0c2084f622750fff046382318105689aa1c902363c1b7c0dc603790de9d129c84fc458d012c96fc808f31dd538ca1c760e43d118e08c60415a26a872408d8f06df0c18d22342ec91ffe0d9a037601c7009e484ee489d014040bdcb7e4089e22fac1dd486f04211223cc87842ec91ffe046c436a236a91b5686d6501da36280d8c0d8f036481bb81bce0e36036601bc40dd80dfe1b7d22acd13d41140489d0138409c405ee47a7a20ad17d61b9802112d9446f3a08f61dd5064947ff82a7c0a840a7f054303d3d71568d8f037606e606ca2379d07752e33408d886d446d5236280d8c0dbb072b81b881cbe094e4657a9365186e05c80330a1684259423180a08174e105706494362236391b140d8f036a01bc01bf40dbe072d011b1118e094e453982acd150c0a060657a30dc4fbc3ffc14bc0a5b07752df347a7c3ffc1f34b32f4599810c9c544282913d613ba1b560dbe072d2b3487ff830fc5a122ffa07752297870bc388542cf21c311c348e1b4387236280d8c0d8f036481b101b7606ee06f3838d80d9806ec06ff0e2357116e1b209e2ad2a09e5064947ff829fc150c0f4f5c368caf87ff8e160303e86d446d5236ad0daca03b46c501b181b1e06c906dd81bb81bce0e36036601bb01bfc386c454f829fc40968f4f432c1c6b85d922acd14e6094e4463845015a5404e204e3020ad0bdc845605f5823d8211430fc154c0aaa1c260167870a88d8e4b0fa363c127e5d360c92981f436a236a91b568d8a03630363dc22419250e188e1a470da36280d8c0d8f03620379c0de2072103760c0651974b3c6099237e3459702ce857d22ff11bc403dd81f3e0760078303d780f9c07cc03d701d1870148ccf055302aa8155c0558033504021174e0e574396239690e5c8d8a03630363c1b2c06da06eb01bc00e4006f406c701b807020850a03ce23c9921342cf16033356d452d014a81dcc8f4b484d309e9bf92297c6fec38024284814280f38af911e4d21061bf6ab1606fee040042ec22be915f6b4ef42b7010719a4c41b08ad42a58143c2c2c052b347c86690dfac6ada8a4f052d03b99143cb0b20a12050a054d02a586fa237e418208ee69ba0b6e19bc30de206914339707bb03e7c0ec00f0607af01f380f9807ae03a30df2d149e0cd21ab6a2a6814bc0a5b1a3e23d2d6f3a9b986ca309ce050f0df1519ac2f8f5cfd0a7f2b0f0cd21b608def41e968a571bc5840206f36de720a54378b080406e606f38850a054d01e711e4cb6511bce83b996f4e8d8f06c7036dc303e86d446c5036ed66cc211840b41361bd2436ac2e9a90df11bf0d8e03760a82d09dc8bf704d5059bc4df4456993dcc8c50fe419250a14079c4793229fc09c2201a429d029cc30720caf4ba6a25391b1e0b9b03761dd58f8381e710a14d5b61cd433970ec30b0a052bb782852d076c842d1109994f0dc8c6de284700473811d0128e04a4075b01da01dac376746678156020108e5746c501b500db4356d454d01d5911643726046fa1d490864c9ee19a4374f1baf0dd7c0ea4b56d428502a69b70c2239badc10c86eb407525b92155684358456919b4866e4338248c919b60cde0338814281534dce66e608432050f0d3e90a140a9a03ab222c811be8dab46c7836dc6e4c075244358456919b4866e43382336c19bc06710677035280d440d5e0583824c90bb08598162236a4850f0d2150a140a9a1b7081d590ea488b204470554814bc088e125708b20ead041204130226c089c089e044f8252812960e6b073f83a6c0ea00a1e023721b511b548d8a03630379c1c6c0e570378838581cec8bb24324adbf0195eb6f302f722fdc0b3036ff039e22a18138c282a0a1421061a3eb4f985c5030dc2c8c2ec96de605ee44e30282961b885505d750c3604d589f685d92d5c50a12050a054d02a6c6d988abb055f03ae821de36e405c315808219022380ee284004499217610b302c441983a19b00cec06a1035201ab0160e0bc7562b294b50adc096f057d211850d4084262b6d0bb25b5fa266c099c0efb03bf03c2c179c0bd303bd2db010864d4926a067912176486495ad50daad0c280c2a0615818580cac0f3f487081e5959528d8f06c70426811be8daa436303858f3a4d9886d18b6a0429801d68111c327b1dbf0bc7562b294b512de11862134888e0362236391b140d8f036a01b840e140e2f06df01c241cb4368d08040da3957720f3265f90f1e65f90f6e65f90bb24324ad9b8660a36684314818a81da60f6e05e5817a01936065003d0a3cbd3c888d8f06c701bb01c7c07291b3a2335814bed952187e327b03080d51114bc202854290649429a029a80a6c0ca61b038f3399828d370201036631afe0f1b8459361882190d93917648649466b0d94d0c52062a065501e853c888a5f06c781ca416e4323a6640b2fe1e3f0cd74336035d89ec42ec90c928c3f1b0fa32a81da60bcb02f40326c0ca007a14797acc140b301e4444590363c11be8d8e0376038f80da88daa4308036280d8c0de7072301bc40c3c362a0415a231809c42a1442a80a0f84d5013c9154e0a5e16adad511185c115a466ba19b00d6c188a6b84360d078da3ccc116433051a6e0d3c511be86d446d5236280d8c0dbb038401b881c2c05846b9b06495afe214d014d40536065303c7d116408df436a236a91b1406c603620379c1c8c06f16b5920140f83880483c888d8f06c701c7030b8b176436a236a91b1406c606dd81c200dc40e160390816106b9c0b8602eb2d779115c04580415a2539407a04e202a1339385d921925187e0b1f42c8a2fbc0bdc8c3a44e3032680ad4082b446302da867268542173f08b205c301925163e85d642c8a30dc195e8b9b04a7229cc0b4012ca154c0aaa06698d6f1116435ba11bf0f1b478f9fd48324a1b511b548d8a036301b101bce0e46072b81bc4201085360799a3c7d59deace2303b0bb24324a2de816f60b7e065701ec40fac0faf079da1e51116405981abea10c811be86d446d5236ad0dac8d8a03630363c0d9206c403770379c1c6c0e160376038cc0b2285d6461b02a98155c05ee489b080ed227489c60415a2ffc09ec08c60a0d3524046fa56011b548560036302bed1c2c0d3f42c8a3378185c91a26ad88ec703d88334868fad2166ab68530075983bec1eac07b407b70d58968e2088e1dbd355f42ac0d5348044d1c41dbcb47b052f29809a912333c155c05580669819a86a7e84321aa8a1d69a3ecd5146a8cb54d475d3525872ba1cb92a5e8d8a06cb01b500dc0cc8e6a82d1f60f14c3ea0c928eef03bb0caf876703b4c80441925690a8ea703ad03ae81d9c0ed30657a395d1cb4872e46c50363c1b2c06d4036d036380dc0352b553eb5298a97ab54865f21d46187e0b1f59970b1e82cc2187844732fc842f04e69a74210c869f4351543ad01df80f580a1e0669048c822b40edf452f34cc9a8721f081f143381088b0287821de237e1764b50b45ebb4fb85d92d3ed133604ce078d02f3817a6312046c781bb01c7c0c3f050f056a913be8a5f0c210a1e69bb347a690305d84847085a5586c167220db0426148d2a7d44c50a7313e708df4a99332b8200217610b30210619c88b16058422bea19a434d61a6b8d38869c2b2f90ee3347a691134df597c876c850f0cbf062488e2f4719a36280d9206d6676d32f91dbf091a1a6422dcc170c0baf438d236581bfe0a1e052f2cbd965ea37e90dfcaea71bfd0bb24324ad2a517ac0bd7030a030ac16e60b8605d7a38bd0e308e324719a36280d8c0d8f036481b101b760e1606db81b5854fa0b1e42c8ab3650ad404580555880f446f42dcc170c0baf4717a1c611c648d8a03630363c0d880dbb070b01c440e420db71a4ab498822c04b29a460a9f414bcb36617648abb055f02afc0bcc0b1e458fa2d1d116444661e34c7a23b9813ca57d28b331d170b73039b01d440b302106057d215b90b4cca7868f6347d45b9875182cc20f199cb8ee685b98ede848d0d1710e7c0eb303be01ea81ece07b607ad233480bb085981a3085af90cd80cd703560d18c178eac36497281a81675e4bf20adc172f15f508770435821cc22b49e2719af040042ec2d141132c0754077d03c280f100f16078b83348143c681e0bb0b43b45df817801d2e076605dd01f2119a429550aa321ad91ade866c066f0335c1ae60cfa035e045682a7c322e686e874e15f4a16603a241761684885e2076901f2919a4252a4915835d91af692ee4336019c419ae0cfe033f0459c0928ac8865f733ad07b903af81eb60f8e03e483e580f020ebf07b983348143c341407c5a2da8671a1f1a16d40b8603e32cf2067e633b2500a07c1c3c8885d646c7817281b1c071c0415a6171118c06d446c50379c67ec0f4a42408597118d40d76433601a981a9c0b3e0b510a7f04e58ccf19c9c10c86684887e0415a1b111b168d8e46c501b181b1e06d4037081c281c5e0720037a0391c1b7c0dde03848175967b22bb904a72279c0978cd06187e093f022c011b910ae082b46c5a3639663a86c606c782b4c0e2c0709102b8161057727af2115c056a04438560111be86d446c501c202c2419250d880dbb03720395c407a082b44a7232bd091041f211bc88df44570116101ecc65079bc12c90d92371e19be0bdf2c77339f4435821cc674c339c02002ce5440b410010812299519d082da83b14166022fe9a9267380cd265f30b0a665f059860f10bfb137f054e08b3a56959c742ccd7f8c13859ca41660836429fc52541bb81bcec8820b302106660504300b050b2f18950b2f4d7333503ca30b8605d7a38bd1c648d8a06c781b101c6c070614a830a0822c10c499b9a1b111b1c86ca46c50363c1b2c0e0a038501c241c74164302c21e51861f820ad30b888c6036a236ad1b140d8f06f3839180e0c0a0e4b1f061e85d92192517ae0614061581da00f929e5142dc02b2c170c070a470b236280d8c06c406d50382c52a0c52211ce08eb076b334e870b241c85d7c2e180b700acb02d224b2885842f1d0d588d5b43360337819ee068025cd15271e6f046e422c025391736054259df0bb24324a22c841fe8c36061b817b9195e8666061d8a0f85b506b582134c5da1666c162116430ea614c109a05d7a4b651c5e8e3346c501b241b7606d6046f2237d08c4463214becc461cb48d8f590b06c446c7236281b1e070a06df01c24129c8b8b02c2157d8415a406836a4ac381e369e4446c7836380dd8071c102d241405a5413c619ee069e58910e574f8383628f274166015bc2bea614c426a0b30188a14beac3a118ec18e6470cbe216d43e9e591012520b30aac214ae325f19768cb3509940f0a03c403c5c1daeb05b5926909a8200224c90bb08ab6055b81d040eb80eff07bd01f001f0e077042be242690d3c86a046c7219b019be0d8f067f033ec1cb41167024a224a9201008ef14baa24f916d408fe1eef05d85953218440c240e9703b301e241f560fb605dd03bad6458109a4645a1b111b1c8d8a06c781b500dc2070a0717836f80e120e5a08040caa81f368b3303112a8ec0d6c8d6f43360337991ecc9610a140f3e55dc8f2b99310c9610a140a9a19372ca28653ab27b42cc2be983bb03bbc0ee8076c076d23b6d213486c446c7236281b1e06d4037081c281c5e0dbe0384839682010aee61d4e0ec7076703b4c3e10909a467ba19f9614c866c033882da80d580d7b0f8e876299160191918b6064c48dea35fd0d82866c066f019c419ee066e0340ac93877321d801e0c0f9f074581f300f9c322c084d29b3c1f2e8b6a35ad0b0a05998afa57f8c17610bc40bc603a703b484a54b22c1ddd040042ec2c93109940996078501e201e2e0ed7484d2681d5fb2363a0bb0b23a42f003a5c0ecc0bba0aa323bad52aa06b646b7ac8b00cd80cde0645a335c1ae60cfa2a7d0598440524540c8d05b005b3880910eec0eef03ba01db1536c2878645cc88e08903d6e165e044863110d7646bda61190cd8067104bf0335c0cfc797a08901e061ffe321f4264b21184f38a0a87ff84e8064268e8703af01eb01ef60f7e43e103e283d308b331eed0fff18fe82cbc7cd46e6027b08d7646bba1af10cd80cdb066f033f81b0c069a08b38193112648c5b029c030c80cb885c0466331fb459787ce98f3ac79863ea31de63df0e0f46cb0ddb8324a2de816f607640785829797564166016e60b2f03b083c181f3e31771f173187176531e54597874698f1a2cbc3b0cc785165e3a2e63bc31dd459787cc85978f5e98eda2cbc7cfc7bdd155c31d218ea016600ee4b1ce3b75076045998ebe85770c6253b749cd602002c6b46380064648dea28ac0cd80ce6067b84ba122c80418043d2459cef3c10010bb08d7646bba1af11af6866c066d833780ce20cd7067f01a201ade067e08b3831193cbc85f13e230400462d819191aec8d7a46bda19b019be0671066b833f80ce8067e08b3879790830087a421202128124c88ef051306674165e0a5b1e971dee462d814e00c8c8d7646bba1af10cd80cdb066f033f8f1942cbc773416607c5c1338aa6428798bbcc609841c11247374297935142ab8201095604497a812072bc19251b7c0e32082da2de816f6175214bcc48e62c69e590c2e2c4a902142ec9160ca96d0b05064945bd02df8175e8acb0717a1c611b1406c6071b038582c86794630b89d9b50261116850d2009853f966b882dac5286ddcbc2cb89c1b691b6e8d8a06c7836ec1b5608df446f21160115c402a1b1c06ec0383013c50b048b064218244e86c501c28f28c16012cb008de4217082b83360335c8a241925626e8b7a05bd8c4e861ec8baa455731228559015586244175262688556187f905b85d92c3f5621e8aae060d030794b1c132014bc24be0d8c071161530b8b175f06c446c501c41854c2eb912ec58ea170c2ebe6176aa5a60d638ca0e0cc36a1cb4c40217648e0a47072383d1b1406c906cb01b101c6c06dc06ed820ad125e885e122004f18aaf06ca9857ac29820108e57472d236281b1e0e0a038e309a82c0238290e0c8d8a06c78395c2010c2421b76b0b71b7d30a661cd06805870908b8324a1df81e160f1a4651064945bd02dec1e1607d607d781f3117568b370717a38c91b140d8f0362038d9871415d82c04c2ec6120a96206c781c1984ec4520f8c4422caa7c1001102c95e210f7050642a88508838e309d850d8f1f86f3a1bd11b1406c6071781b780e58a9fe0800893246ada357919bc06710340019c0127c9059102d06ac46ada35790cd80cde0338833dc0d00067059270fff050d8f2a850d8ef282ac040211cae8e5a46c50363c1c14c1a6170c0acb05d7a2c192af438ca166e296218482c2981b1e070661350b8605658b479832a3639263c8d8f06df03968530242c2159616434445052e47cf0bb258328910017648b0642c121598159c29780bdd0b0642c122b3d295c36f95f5436f81c640e5a153f10b098452286c3c84c2000ee0888e05b98c20c1ee4860a61030b3b151326af954b2b00983a0c1e47b943ffc0b940b9745d5a2598a9d42d9c0c14a0660c928e32072d1689857702cec3e3c297546c7836380e0c295060d3102e46c781c1855cc609a0b80197216e61dc215dc7c7a0884044610570a73129d2a2f21db04004499211a111a4845204531602820021761132c681e080085d8582022ad80ab807aa057da1a791a7c86a043360336c19be06be06a3835e820da2106454b019190c988c320659858884472fc58200217611ffe2ffe426502658132e04cc04cd039c81d4c075403be03be81dfc0f0a03c321e201e2e15b802648c099149e0aae06690297980d433486038909a4447036391dae8d8f052d039682010681e603016ad22e31a071daf300017650bb2428502a581de687784c0b83b5d340e8aa60555019a820108e574396239691b1406c606c7837580de00720037a0363859e22d5b172f082b87ff8bfc41d9407b259bd0c3f072ba7c1d1b14070c0b3d06da03702cd982ec215b9057c24c9139c2f8e4298039fc1d660eb6077d83d580f6207b407b7024e81196bf8a2fc6b36609920a1e17e70bf7019a4172f58650cd210568295d7ec456648044bf410cd806a4035609efd19be06a0035c2f368343034ccee2c142815340a9b054b0bf081dbc8a5e04470b4d016e62b0043352cd897d8a456910d60cd7466d219c10cd80cdb033881a780d6c0cee06a50357808c22d2f42bc2d8997d302bed0d408cdf067d835e8125486464317011e17d243ffc2e1415840ac4040042ec23ffc5864869e4350219b019be0cd70352035580d580cfb040b22f1d09288480021302e5d42ec33585840ac8a2135040044992bdd908e004710473039ac1d4e075a075d03b1c1d9c0ed302010bde512342995110222a680a900a96537d075142640297962d4b21059bc843216948287809922f4544138105011ce04740475812900ed00ed617b1a456920d88a9b5a130752452f024ad0db48db6436e236280d8c06c9072b81c441c960dda08040b0cc19a42c2805b98840117648a9603ab2badc15ec856005a5a1691170e063244d5a6699795a2a6c20da906c035f235f91afe915a03360336c19bc069e035b035281ab6040042ec240d4178e856e057b2311d0ac40586168a2211d5534bc85149e0a5e052d8b4240edc9b980326230c818b691ae17648649576b217b017b406290315031580ca8075005e5817a018f62c28168483bbd16e60a571078a14280f42af091e5f06d452028dab977dabbfc5dc087104388a36280d8c06c406db04125776430fc0b880ba61771974d976e8bb810b882ee542e80bbac15ec856002b102d2d5a2888f60423020ad447a26d10fa90ada056d81f51447a0b5a510c1049861f8408d405a8d8f071f061085a3a15805d6e2bda0e20871146c501b180d880dbb06db240085d92bac508240826044d81138113c0e9b023621b511b548dab46c501b181b1e0de7071b01bc40dd80a571078a14280e788e76575c817b9138c050645ff84f184d58995c4fb410010bb085780425815b85d36b4520c92ae7f45bd816f85850ba8616e60baa4717a38c91c668d8a06c781b240d880db7036b1715968481dd116e60a5702ec2b67d74a410605d2c0bc7430c018b8981c1ab158bc356e080085d8457b215840ac42d144423821285d0a0bc74356235690cd80cdb035b2d8a896fa319818ce063403e828f6c7a74b8a573ec2dc953042ec95a12077103b601dd85cac8aa60555019a820108e574396239691b1406c606c7837580de00720037a0363859e22e59168a2105810568a571078a14281db68eda427102318541684f145ff8a0f8423020ad5ab63b6a0800ae33435b235b91ade866c066d833780d4806ac06a381ac01a7e2e40057b215885a28884702ca22c2c42b8854850a3040042ec215e01096056e168a22f1d105c0418030c02f9d162e8cb3237b05d856140b8bd0adcb67608008af642b0815885a2888475b170bb24324a246816e62dc145eb02f5c0c280c2a030b02f28179e065116e4a33585c060c4a428503cfd0f2caca946c7836381b660db7102e01261125e904914fa223d80dbc90270415a1b18482a08c6037a20808200217611ffe06b646b7235bd0cd80cdb066f01a900d4c0d4e035601ac81a8e06aa0358034fc167c2ca646c7836f81c642dda42bc0212c15b6056e168a23e99178e882e020c0186017ce8b1745bf832cc0b848bab44a7950a82002176115ec856102b102f1d5a288847042502cad17fc85ca120a22ead0a1405c415088f3f9080214285ab28f3f43cb223d85952910d09310bb256d2233580cd4100856a60b3611cae872c472d21cb913f40d8a03630363c1b2c06da06e981b800930892f423d0a7d1129c841102f302f48090804e6542905d850fe22a5858502d9242b70b6680c44861806191caa82ec21ad91ade866c066f01ab00d7812f6178f0400457b215840ac42d144423851985b0e5e7e1a94062242c3059482ec235f91afe8cdb066f035281ab60bc7555321618311435fd19bc0d5b5a590b5a0f790932431121ad90cd80cfe034220a38669840211cae872c472d21cb91b1406c606c7836580da806da071383938542886e00497a13841214063c04a722d69115e05d111bf09aa022b04fc828503cfd0f2caca946c7836385a22a85211be88de423102168129c895b12570bb244cd81338133c0f0b03c503c68179c0bd3150a2363c1b7c0dea072d0402043f8850a151281de9129c854204638a0a841781060519433580b7829fb127e0b2e9635c2bd90bb0856e05e3a18603114a8c45d9419250a680a6a029b01d001d6e077e03d603dac0f700c9f02648287819a40a575a2108c60271012181414892f510b8de78200210f12bc4205a09c420ae41e2850a0799a3c7d5a120edf452f2d089630115a85d92246816e62ceb46c501b681bac06f003900b3811b1686ca4363036580de80e3a1678813e9135605ee44e3013c517fe282e187e26570c390c3f050522839138c187a0d880de71670236d90d8c06f11671020ad118c611e1354045613e71049136887b0963622a6d659436281b1e06c454190b7353f90bb248042395d1cb4872e46c50363c1b2c06d4036d037580e200e4a0370012612b54047a14fa2253915760abf02f303cd9118e0632046f22e985a3c19250a680a6a1567064945bd02dec0e920f0b07bd81f581f5eb2c65850b0ca17568e2f4719236281b1e06c4084d24f18c0e846c83790a84514e6a8f21b1c0db70727824bd09309049047d023d853e88fa64813836ed15b60b4f463d036280b9490ee09c2a786111ca71e0928892a4200224c911de1e5a127d0b87062f85a682a1207b86c725665634c100112648480233f0d8e21350400450b841b020f22c7910830b18d15f68afa42b10213c40b4153820da86be4360a19b00ce20cef034f01a0411a48afa4453011488504841961945f8c5866b0ae0d8886ca46c5036580e500e3a57792c614c61154f90430468866ba19b90cd80cde035b035fcbcfc223816e6a75220d8115a586d05d856220ad150cd80cf7034f0b12122b48cda43382336c0ce20d4a06af2b428200224a915f6841c25c105d8561fa19b00d6c0d7653690cd708ad0b0d91a7e86a0466f0337c1ade0d7a536b0400457da844057d416f1274410010bb08afb457d215840ac4b08a111c85724cb2092f4b4f094e834f234fd0cd80cde035f035bcbcfc2b780adc40fe580ca26a15fb0231c0a84046c560aa363c0dd8071c15f5abfb86e5837781bd406fe039203968567e8ab3436221b2909f00d8a06cb037581c74816a44d42bf604a7229cc115e046c44630afed1b1e2a3a45b924fc86c701bb00e38082b44d5205a85d9236ed1b7c8d8a06c7837580e381050102d213c5135659aa20a059c2487e253a0800893247ff82038101e0408022502258112e044c044d012781cd40738073f01d080e90074a43a603a78564a8509028502a6c152c0e77439d21324575e8448084d21d110d888d8e46c50363c0da806e10385038bc1b7c0709072d040205682aeea20a00b7254eb2b714459011b9118e058404a7229cc171604b245d7a168058fcadf5155c05500553829780e6caba7097f9f0e85d92192516ce1dba42680ad043e0e2b4c0745a791111640d8f046fa36380dd8071c036a236a91b1406c606dd8379c0e1007320378813f1186e0c360657a17b9138c0c3b04efa283d221888c704630a6040b0812b44415a1080ac04ade556e4900855a09f0783a224bfc4d448d8f06d585d354960237e5682adc256983a2e3e0e0bb255a603a2d3c8888b206c78237d0dd8071c036a236a940768d8a0363036ec0e100732070b0161056ac8c37061b0812d0bdc89f222750bb24324a16450b208b8a14c082fac195e85ee4543110c82ec2acb50c300c320e55215b8564e16520bb086a40356084742ca42ce856663a2e56688a860559a29cc129c88c7103d8a81c12f6882b442f29409599064995962b2d8657a66390a740542151d094e95240622830c030c80bb09caa5553a76246a542e1d0904132455720cd215828ac350b602b1803a222ddc16dc073647472296935ccab28562a0b730e6d21fc480422e9c3e0e0e77452d063e5574c89a8b604ab9d15dc2b07452f01cd916ceab2a55e22b030e6d0a1b0e7516bf1a570a1e157f840204cb2a4f61cae8e5a4397295681b140d8f06cb03a390db406e002d8863e447ce165c1cf50a1e15742296816ce18f91574839dd550c7f5224ca831e16ce876a55ca1d1255b22eca1764aad645570156020108e57472d236281b1e0e0a0c1324bfc53448c1e02fd0b0684658287825fe224e46c781c180e382ac915650aa5d12340a5a3def0a4f44050bb2555da29780e6c8b661552a3a3917bc2a95154d017b91d16963e42b024a994d122f79552c10c819a42aae5559a2d9c111c1cda111c0736452d0a648555a82c208901d120bb0a106062522be91ade8bfa2ac512ff42b7059485d923129416086b645fb819b00bdc86a405678165115b455f225b68acb0573957c839b2996534ec18600e74960b0745a2ce8116408df436a21b591b1406c9072b838cc20101532175f0b3a097fa3a2d5490312a1b1e0d8e54fb045610570baf54c08bae821f02218415c2be915f6892a424a210700852205a191e864845d9219250c600c5f02f7231b8657c6b5884d41ad91ade866c066f01ab00d18992e1264908b0625224f90d6c8460219324f2205d0b3b1ee709e6023009ff8499233f80d08093e423f0972952902acd0c928a760258951a8324a37e91bfe8d8a06cb0395c0e340caf42e30baf94a484f182ec21ad91adc866c066d81a900d580d4702ca215b8178e8618213108af13ef0a9a318708af54710c2e0c4524464236226a8c0ec2cec0f2488af150109f78271027194a345f6c324c16600f028b2e059783c19171604580b5ea61e90261560828501de91de495aa4539822bc488e1bb2187e0dbe06f501c90129c861e02a10a0b856f0b2b8457811e932a430fc0dd80e3e2b050dbe06f5025390a8408c7141d0db720930bb2437601c703bde13ba44d4045608d90ade020b08169135046c8503046c826e01001148c8bfe4214848294fa049886dda36f91b140d8f06eb01ca00e38937e40b88fee52f824be08008adf05ff22cad109c11860c9286e446e5236280d8c0dfa071781cb0156690e217570d8f06c717e3853f85248324a36f81c640e5a04a72555c5d5c1ad91ade866c066f072a00d78321e53648509028502858142e0a9a054d81520152c0eae54df22468538c2659528910084f83a956816740b3b03b121d814da23afa3e10867c466d81a200d28108f42ec271b517cc28be0bb0864645ef862284e70a698535c854c4409220442a5041b50d7c866c06878349c09a871b617bc299106692204852d075185d9236380dd80706038e017b92c7c8c1a02c1215d01816082b421084f082a62969824922a5c493c29694bbc2cb8531a844802cc0ebe82cc03af91764a98246c7836380e0c071c02f72306852f458fa143c893a52b01926143c26594d71094e4483882b86c781210888415a00b048574105712e5108592fc8324a36f81c640e5a085822eb9170e05c452ad0ae60573817b915a420ae0a9c106d435f24b18f8441104111620ae0bdc8649471b21c711b140d8f0717836f81cb410b045d722e2c171410b3129d0c97074b81d982a8c95a522cf087f0222082b8200221a810e4205a0984114409290bb242720271c458e17ba0ce045124d3a293d459709ab4876c282913ce89ee08d90cd214648a4dd0ef80f5a54650f5f820021761524e899604cb8133013340e6f075303c3c1e2c07804783a16c4302e8a962fed282854160a0b85164850a054d015204d70291842d883af80e880f8b479baa44c3c943a380ec40f97479d23c9d520e854204a7236ed0dbc86e046c501b181b2c0e2f038b01cb93414a4144ccc4b0a0a7428ed04a7236ed0dbc8dbe46dfa36280d8c0d8f036481b681bac0db2037a036381bbe04984497a23d84d10082b520a821688a0424c912cc205c44638363c1b560dcb06ef037a80e48207b121fa11b12cda0b7f02280115850a2082b4362236280c4486da0619012610c988476035f21b050cd80671034101a04ab1c3dc90b623dde0b62a0a20c92a50812ad088f4209286da46dba36281b1e0dbb0372038980e640e320876a253912140b9a0b4982ead12f68b8714348caf852b8a208129c8dbb436f236f91b1406c606c781b500db40dd606fd038bc1b64071606c701261125e9049047b0a0b0505c10270415a905410b426b8144801f191e948c6a0c7c89150643c16c41f2ea8891445899fc559ca224510811b24cd40bab4bcb22dfc0a70a14a156684f809dd0649502e2363c1b960e32072d0399c21daa8491333229b8153e285c5284088f412140b9a0824a25ed175686da45c383628195e8e2614320118808d4082b447b286085d9231cc199c8c0716bf0bb242f722b5d051415b8595ca0b0505c282a429d090fd16fe285414290f8b82d883e5d189486b646b7219b019b606be06c301931186496421764864945c3099c0484ca43f45d5a24bd0a740cbe05cd01b691b6c86dc46c501b180d920e1e071b0373c0e220dda059f82d1d4cc684200569a06c83e5216c47d3c1f210b621f4a1e4e85b10f250932537c8295c50228a16140c8a0790a640a6707b3a7e3940da1d9843b41f224df40ebe48ab040042ec22ad8156e07aa07bf83dc9420c2bda080085d853972a019156c0ab703d503dfc15ec869e4dc506a0849929ef50a640a6707b389f8d0a140a17079923c794d7007ae53f6025391b768dbe46c50363c0db40d8e024c224bd11ec082b4813812193f2c8171118e266646c7888580a74223003d129e287afc3c794fa4094e46dda36f91b140d8f036d036380930892f447b020ad204e048603d1299687afc81714ccc8d8f054f8372c331c98f905cd8322d4cbe26124485041f54cd008b703d1218d0118e11991e650d0e069b1dc5937d214284d7005d853cd218481e568f3e4311235bd19bc06bc13d1825391b768dbe46c50363c0db40d8e024c224bd11ec082b4813812193ce481714ccc88c706c7814e8442c223003d4259703e941428142e278943b023ab91d56a74f4463881714ccca21606c7814e80eb0a23003b129b40b2e49d3d40b8a666503a8363c1b960dde06f5037d81c64072413bc829dd1e368b87103d8bab829d06639173627661398288f41214107d4497a99a008c406da436e220ad1b1406c904d5037481bb4588a118e223004bda519811f40484031129d500c988c32062d83d2d1f2e8646463502b6c1aec866c40c106be4dcc019b00f4c8d764d9f094e46dda1b791b7c86e046c501b181b1e0d9606cf81b500db40dfa071781bd00e2c0d8e039701261125e88f60415a121810b4085e0236222d94e60a6820505227b8559c1e714da23cea1eb407c807b903af848aa850a02a403cdd0f24a6b807c5a9c1c129c8dbb436f236f91b7e86e046c501b181b1e06c906cb01b681bac0dfa071781bd00e2c0d8e06ef81cb80930892f447b020ad090c085a02712684902e29999118e0d8f029d08858487e8f4a45bf86e600c988c32062d94529309a1fc82ec21788189c0c4f031401d381da40bb603e5232191aec8d77435e235e90cd80cdb066f0337c19ae0688034a035bc1a3406a0136fa2a588b8c10014dac8a1611330583409d0881642150afa850b8c4a936a215208b8c9a8c2004212c105e205a4d9e8adb4d9906464f8ea316c978c10010bb08d7646bd219b019be06ac033a01a8015ec8afa42b10158408788bc744250319c96fc10901094291a446663ea167410ed505925581222c89e218645e5a17bc17ba12f6907d4ccf0b3b11272558141648d8f06c7036dc2e26a046036a25940878488cc645c7cfc51742ec90dd8071c0c13294b0ef7c2cec21da8d8f06c7036dc0e0c04985349892f831a026e85ff423d840b8082b44a72217c1b76858046c501688f27c3628d9bc446c643c121009c21839129d0c320cb9268208a00ab38324a2a184cd45a260c92a678502e299c11b1e066006fb0a7784a7236ed0dbc8d8a0363037cc1c5e07164cdd09761102a05c8324a29dd19340b872b47225d0c930bea09e50c76476305400c79241a45c3a4268b5f86a48324a32f80cc02d2a49ec17ba1916965c063301e8909088ec631f25972127e0cd24c870bb242fa017e0279412611b6c8db743630363c0dc40e320bc684b2883c95a78200217613c82160d05e3a13a113a489b63c7d06495306212b809620a73053b012610db48db646dba1b711b748d8a03630363c0d920d96070f038d81cae06e2038081c441c960e3206ed03958195ea61c4324a987d2f1a0bab459f8199044b8971e1ffe3caa0b38237e2e5c1aa21ffe26184bc68f2a85838b2a87ff82cfc1e54a60d485b0a5748a7076644090f0703e323d7c1f4e076243f924df4ae724d95277096fc4c00a332436d236dd1b140d8f0715838c845a890ae17648fff03ec03ecc0f6407d142d883e3d08f40498436d236d91b6e8d8a03630363c0d8806ee070f0395c0d9806f1038881c841c960dab037f02cfc1566a5c107cd22cbc4bae082b42b401691169684b005c78108917e618ca1ffe25d0428501e791e5488c60457846c8324a3ffc4b888c9a0543013d04b8e84b0125b0f2a82d222d29159e18ca0c928caf432c1796856582e382d2494204ab425844243024384b420ab35284a192511e60498436d236d90db88d8a036301b241bee07260371037684b4e05444665259b8324a2a18195ea58f52af02e3c25941bf94a4a8d8f0479836dc24c411682594963d150c25274479812610db48db746c50363c0da40dab4acf0c5b0cb925514479812611b6c86dc436301b240dc40711072f837692b3424bd0db48db646dba1b711b1406c606c781b240da406e203888397c1b5606fe06ed095c8559c11e903542ec90c92847a12b5a3328195e8b8f4aab256645430949d102e08ab49fd0bb24324a32bd4aa28b8f0259294bc083c54fe083c113a02772291c31e4395d44988d8a024301b68497c94bc0bdc8600060504f18324a9428125e86da46db21b711b1406c6036481b101c4c0e2b072b81b881b9e0711072f8376810568caf45d9294d408f40b8f1297817b915d40b9e16bf05c61299011e82594256c115e206d48a3018c42d3415b85934271881b42b982f741761189c0c4f190f06494665252386fd240d037f419254a14092f436d236dd1b140d8f0362038981b5606fe070d838c810568ab3433302d7d085c0ae71287217105d5c30fc08d888de422c059e8243088f4415c38d90e388e3a46c50363c1b2c06da06df01b29131429ec290c23282364424436241b110d948d8a06cb037580e5093be0d900dda0415a2728278c363c0dd8071c49d50e3a49bf047a49d30d9b08630d160697207c8394a4df824c21b690db88dba46c501b241b2c0e3606ed039581764905011050323d09e28c0a0bdd047a024c21b691b6c8db746c501b181b1e06ee071b0395c0dc406f103888397c1b5606fe0559a295d26242ba8218c2b985af410010bb08fff1257a2658132e04cc04cd039bc1d4c077c03c323c3c1e2c605e17648649461f827dd13e68cbf2c6308af0e7524501233a92990b8804b2445787908625a162525f435ba49082499500fa30b81e5ca49f045784b28324a171809600caf44fba2a1827a49251192e076610fe089383e44171044eca0c542ec22ec90c58062e0330a30b80b4c8c4b48a301ad90bdc866c05fb91378324a142848f4247d123aa3c7948ee3cca0c9287a0523b8f2e8324a3cad1e7c8a86045795949236212c044ec865808dea19b00d6c0d760f26062282e204b2832321af119bc0d6f0c45064947ff81f601f660eca03d901ef848aa850a03cf23ca9150c08af0236232bd09648a06065f89f78c7ca453862d979683232322d0c5c9052165c243548950ace10570fff028505c983cf43ffc1e5488af11bf0d8f06d581bc80dfc046c44f9a2818559c3078a8c419251c640e5a08598bab836d038bc0e50049845d5a2d18647419250db48db7482ba36281b1e0666072b97da8257012c4b17c171113b417305d5c6cdd141430fa187c333a483c8d8f06db824bd097409760559a59205d5c1bf81c640ab344bd0bab920c2363d02e419250dfc0e5a3279085e09190bb24324a3ffc18cc0a5e0c2c88fa90bd40bd7065583ec947f4223e1ea50b9a0b5d0b3a175f0d8a06c781b101b760db7024c224bd11ec082b4483811e84a748fb047e021fc03e4a82c118ce0fa64487024bd446436de154c20b0463388ec87d342dbc46943e9a471c8aa611cf23e5824c28eb0497c192547b08b7b02df08d70447c0f4e50582319c0fa0890e0497a88602d742ec91ffe23cc42670267c1e1c90084396288f80d8c0ef746f78a4a91d588ee520108e57472d21cb91b140d8f06cb01b681b1c06e0024c224bd44be23ac111f082c118ce1e9a1ffe223e07a7a82c11ffe0c6703e8a2438125e86da46c5037ac1bdc4c7e44c0409e0bb0a0b045fd0319c420c23a045bb82dbc0f8c8e8e10800afa87ffa361845b897b85d9219251ffe0c5703ed288f81ea6a39445b788d283ea482c118ce07d44487024bd2a96292e1764864947ff88d9d18ae0654074f01f6946d220b044992176117f60c4a435b219b019fc0d1f111f0319c1ea687d44487024bd0db48d8a06dd837b81496853c02a0029fc129c87a144a78140108c024fa16ee21fc1f2d235951ae08d801ffe20b04633816d83e8c2ddc16de21fc11a507c687ff83ea916de8d2e0c928fff11a4a2de816f60faa45d5a38c91b1e0db70497a88f81e9c890e03e82295d119c2ec9463a84ce04cf88cbc1deea33e0497a1b710d920dda2b5520b0463581e11121415aa46eb237691b1406c906dd81b70129c847a0931093e453d90168324a8c7d0c9886581192829290a820caf472ba3628f7c437b90df08d8a06c781b6845881262125e954b0a4d0bb247ff88b600e94106c111f03d3d45fe092f436d21b711b1406c9071b037684602a0b045fb817b91894864c435b235b90cd80cdb034881a50143e8a321ffe22fb1f1f0fff048701f4518ce82c20800892f436d236d91b1406c60362036ec1bd60dee071b01b3045b2094e5058289c045d088164479966f82002176117648bf705fd089c00bdca106057b220590ac008460aae820ad09ac108a0a804c7e45a082c21b1e06fe072d15598324a3268ad3412101216897a17ee0c4a435b235b90cd80cdb034881a500c688b1a09ac20ae143e21fc457f064946df01bf81cb42299195f0bb24633819310cb02289514aa8adc452624be455022ae03d32242c0908082b441f823cc2222609a44be848606df220ad1b1e083f304d06494362236391b140d8f06fd038bc1b7c0e5a0657a8a640f4c85cc04850575c5d5c12100a82094e42570ab385d9212610db486dc46c501b241c6c0dda02f72307809e484d02dfd064947a521f19121c092f436d236281bdc0e0607130395c195e85cc02a082d7d149c843015d70d8f06c717138324a1bf81c640e5a0559a42f05d5c10010bb08bfa108302bd910642bea0da8a03b46c5038d88284100108740afb441d09d2824c2897c497c121111fc1219120c88fc415c19985cfc36e944ae8d96060b83958647c2ec90db48dba46c5036581c6c0e5602f72306c647c2cec81741670b604395d1cb4872e46c50363c1b2c06da06c701b800930892f4415a242811e6253a0c6882c20d888d8e46c50363c0db40dbe024c224bd08f4090a129d0c67418f0b3b06c790238324a36f81b9606fe071903968195e8a8602e6041f41566978d129d10b4175d0d8a1c6d0b86056582ebd1c5e871846c501b180e100e162579085f10570e2646c506da853f8138420588d8f06ef037a80dfc0a0a4559a279d14e6101422810bb2502d2414017e619220a5228fe21682eae14ae880a170e19862f2ca1b60625a35bd19bc06bc28c1064950ed214d014d40536073f03da815668cd206fda1b180de20a5710f5082c143d620f1423920c60bb10a570bcb28789185c0c3207af23c7d116427de0bb08c4b46b7a33780d780c8b45fd083c4a9cc1001126485d850c4a2258112e089a03a103a5c0e980e9e02008101019a421b545d9886e018968d6e46b7a336c19bc069c06a3834fc0d780a5702ec25e5919168646465982fe80b1449fe14ae1796465920c582ec286bc415ea10b097e2295c972c86902b600c4b46b7a337819ce20c7454b829680a5808cf08790c2e02ec282c10be0061805ef83a2d0e748b3a04590237d0da88daa46c501b180e100e160c7c85cc40b08064647472164514b40b8b039b22dbc88b485710f82847e0800a16b42b70841820d80c4a457d22bd90d6c8d6e5095084b51064066c066d820590d4206b2035f0361810940b0745ff283c51616064c463f82a3c32e484010b4c30c8326410010bb0a10608360312915f68afa435b22b780cd80816435602b185e3c10010bb0a11f430881848184c078907db0311d19a406b646b7235bd0cd80cdb066f0335c1a8e0d3f052b884e415f68afa456f02b6c102c87d242b102da81f368b3a0fd2883e03e7a129f1dd7040048ad084b51dd68578042582dcc102ca0f8441702ce80b123e6e08008af6441920ab8200215b8420c0c4a457b21ad91064066c1055a1a8483bc14e8330c8400421e84720adc2f1e080085d846690312d2a7292fc435b219b019ae06ac02b702f1d158c561a0bb0a1080669082bd0bb085f010830afb9083015b857d41a791a7e866c066f01af81ade418214ae83c611be86d446d5236280d8c0708070b16518811a55811b1e047a06c7036dc35a4814a19a420c7491905e59322817f143360346c1a3e0698035203558080085d84625235bd0d708cde066f834fc0d780d360645a2fe818ce0bfb031a02bd910640816442388331126489e604ff029f909702cae12648fff054f22cad12d42e5e4176831217be18f90c8d05d8432625fc50cd806ac0e5402f1d0c8c9121209705d8435f235fd0cd80cde035b035d81ab61190189710234886892f82ec22f1d2d7e1ab222b496bf19af0400462521ad90cd80cd7035202059108e165212e424fa17648498436d236d91b6e8d8a03630363c0d880e36036601be80dfc082b42f722acd227a108a410684380b5f219b019fc154f104485cbc57dc1001106c08d24679a19c41ae4312a2cfa312a14b4052a0edd0bb24324a30a80c2c141a137c291a17648c3f05cd812f0331c09e731b1097a0b49a150879fc14a8645c2ec90c928629062b0b4a85d9217b9135e44ea17648b4a42d222fc840c404b2441f016302b641925197c18ca0d4c0d4e3b7910b045c38caf86c7036dcb4fc4140279422bc08f481460c928c9a02e3157e884324bbcb0545c4c497c237d1b5486c602e217b784b9894e84ad9dda8324a7c1c218a806a1b1406d42e2715604497a12b82e268649436b243550d920660222506c406dd900a85d921b511b568d8a06c781b101c6c06ec0278a13c9135609aa02f722728415c5d351b1e0d8e0376013c509e484e22f8704f2496288df85b3816c4773c2ad8156e2bda18ce72a20bb08c4e06278322919a44b8630380ab34ae1237f9118c06c93bb90e2f480d1e59838b2803d0d8c362e1c56871646c501b180da806de2e4d102e4ab987e941b1e0d8e0376019253f8c1ff00657a2a1815669ff4438c238cd0d8c06c9037d01b5814ee895f11bf0baf45d7212c417367f1e0c929fdf0ad507964175e86600f24a171815668dbb46c50367c0da808de446fa14102c4022da17140baf4717a38cd1b1406c906dd81b5811bc88df4463918c85d9230fc154c0cd3080421cb13e0e86c602670267817a606f4072395858f96094e8fdfa56a83cb2181f45d7a1b51208079260c928caf454302acd14e610d50ad5181f8f8707e790f0285b808172363c0dd856aa0c928caf45430173015668bae4539838bd21aa0d8a046f236ecba5c395d0e5c8d8a06cb01b501c5e06e020411f07080407cf516e60b6a0f8b87c593e3c1f794fc983348fc9416e03e547d551aec8d7746bda19b019b60671066b833f80d080691069581a981a9c06ac035901a500cfc1167059f07c603dee8a16054581520fbc416e03b941001126485d84f2f27ca518b61f5a05e3a70983ec88c6a050f85bf9145e89a7047781238102c893e4423958b820027d6c143e16fe4517a269c091c0816442585a982408a46863382b7c17fc85a942409c0d8f8ea1ab11ab686ae43360337819be0d0f0693835fc1a4c064c4200214e018b606464322230580c100c6a050f85bf9145e883709a906494817255cc3e2a0d8f0657a3638150c1e590559a2ebd175c84b105cd84354129c981f06dda29dd1b1437ce16d41f164f8b819310d7c8d7f4336033781aec0d5b0f8ea16e07b9417613e3006464645a18b889047c402ec416e03e4416e03e3440b91b1e0d8e0f2c98bb820c04d48304030385e3c1ce00e88873a4f83816e0201076b23a8e1d461cae8e5a4397236281b1e0d96036a036380dc05c9a153c864c462d85bf90c888a37143f0dd62b551e3f0ef7219600a700c5b0323235d91aee86bc46bda19b019b60cde03388335c19fc0698035601a500d340d6f033f077803dba8c3205978c4b849927aec1db68e7703ce2459c3cbc8a9e48ad014f01e6e8f1b44590237d0da886d646c501b241b760e5706ff0402015668a7304a72435512cc0b6e049f229f91e7488ef02408926861d059182ec22ec918948c4642cc030b8185e0bc745fb879c43d56077103b601dc91db49e6b1dcd1167054f214f03d301e9548042395d1cb4872e46c50363c1b2c06d406c701b8011be9e534b93222c877942ec91576055e3c690bb24f46a79113d0a8d8f04cd813380dd813ba1e0c0f8b4793216e02ae61ad44559a29ccd69479111b1e0d8e0c2e21b511b5486d646c501b180d920708037d038581bfc05840559a79cc170c16461164045814ef0bb2439c01d080e888e8b439d2791111640d8f046fa1c700da88daa42f7236280d8c0566038403858878c100125dc84944c23211e0ac4c38bd1c668d8a0364836ec0dac5c9a1e0c0f762e4d0acb05c30b1e87178baf88c70f1b85370a9e8323230b80c5879160c9285c60330060704a7429d8cf9436ac2e9a845811bf160d026909d284fd1e3d8268881685d9227383c5e8abb02af01d081d7407714abc83dcd0b7055f20d220694034d1e0482002787d101c0401020201cd92a4e9e263bcd066c3bc70c5b032321af11af48cde066f835bcef2c17613bdc8538062d819191aec8d77435e219b019b60cde067f01a440d5806be034a01a681ade10714ef0078100b300b2f0623230bc178e8bf73bf9093248b382a7914f4053e050f824f911de28be1764876c03b923b691dcc88b2046fa1b511b568d8a06c7838d8304c89ab0bdd1deb431704708323446f50cd80d6a035b1a248212092688df1de388b8819d043d433980d6c117110f504004499211c411cc28be0dac237a22b4549e12bc16bd11bf04f24278a1078805c2ec909dc84f142fb077310c74110c4cc52363c733c2ec9187e05ee4308238d91b141c7a22381ab212648fff0299024d8127409862c11093245330a1f862d8a32859f05a982308b2b820021761154e1bfa4ec021d040eb80f7f0203017783b5c8a9a2a2f1daa052d8f478d6d1ad487198bae8ec4076700c8c8d76435e219b019bc0689035f01a68139c09be453d0405832642738ecac61711b549116436302e2c08b05ede18b61d8b453d0470d147c064c435f219b019ee0d3338ab09be43452336c8bd41428142c09be4e1301a290c8c8cdb06bf12bd82ec2737c0c8c8d7646bba1af11af48d7b43360336c19bc0cdf03388335c0cec0cfe034481a440d4206a40353035381aac06ac035f034180d2806b006b581a681ade0674033f0755d1d2e076605dd0551922ce050a050b1c268ea00750c3a8e0a1f0ea886e3cea7c1428142c703608009d480e06a5cb108f014cd442508168e5c1cc78200224c908e20472124d05490e368287c5174176139c61cfd45d98136817f605fe026e026e83a340c46462522cb83a3a854908b3a1ce00e840e77451921ce908ec091b059f016a41d1c8b6a0d6b04268303e8daa4d6921b180b8808af2f6f1531480b21468b9a41001142e0a9a02a40744508020a2e428e0707424a4100112648fff040b27405105e0926423f01204127c84610dc321931172e0cb60aa20622849924bb9092888ee254f05d845e3a73dd0a140a16054d1c2682002273839d811670e13226dc278094cd441902f9d185e19320800840404df229e82a4e864c480b214e0123e28ca08008932423882398b964100112649c530e4d2733508e20472047301d98e69c2cbc3b0433dd0cd872a218b618a6028b21524124c91be19ef04004e57a5519394a8d6f44251541820027309109404280adb89d28e5f219b01a2e160e20310400466b81a24102c84e0443914fb82002176117f6123204db0322d102c8d7a443915e782ec2316c0c5c1c9202ec24bc45e3c2e68aea417610d5806be34b50400474b855190d6c8d6f43360337819ae068c040b221c880c4176118b6062e0e340629838d61c890e48a2fec8e1c10010bb08bc746ad2336c0d1409bf442514a58200217610a8c05490e36871d90cd80d760645a2fec178e8d5a46ada336c19bc068a0340026fd0808459e08008932467f01a2422ce889702260101025e026ee08009c6a12651b980c99047104730516874b81d982a8c8a5b035b235bd0d7087a843360337819be0cfe067d01af01a6c11670645a28ec147c0a9e451509268200224c90bb0850a050b02a68151605480e01870790c240e9703c481f0417740f2b452d81ea1384c0c8b4b2e028f80fa49ae945b5011d811de04780af62212809288cf7467d219b019bc0cfe06b7824f90c448966059706b58165e109a095a0f9b8200235d91af6866c033881a240cfc1c05137d0c5b382d040044992205910f48897044d016602ca419310bb08d7e4dcc0336c381a068a0645a2fec26f410011aec8d7b4336019c40d12067e04dda212808501252080089324238811c811cc0926433e2336c0d28145a080089324df82102411cc07660b9a0296c0eb09b98209b0400449926e1508100897044d03a5c08020404024d01270371e85d847ff86e30371a1b98032625cd118b605380323235d91aee86bc46bd235ed0cd80cdb066f0337c0ce20d2b069d01a901aac06ac034a01aa81b0c069a06b7819d00cfc0a324dd5a2a2c37788c6a031a02e5c37682f1e1ffe0a46424082e5c376c8621165512f54597862282ec22ecc185e13034a2924bd50ac20b0f02b90b278dd2a30bc209693034a2922c3c97ac1761178e86340dcd02a79146c0494462524b7d15e40b3210f50546048d8a4682ec21af91afe866c066f035d81ab606464d060c8b852d8e7a88488dbb850b09cf868ba34690cd80cdf035f035e89ec469902004273814b61ab64d94024c9365c11670db8214480a220a6f0323224f91aec8d7b4336019c40d22067e050fa11f849346db0143e869149ee06928200224c90bb09b344336034ac0d5806be03262316c0c8c8d77435e235e91af68cdb066f0337c0ce206940355036180d340d6f033a01a800cfc0a324477811e0127c8a7b023f04059148c8494450b818d0367c8ab6055b8101810f48af645998188497ac1761178e8c2f0981a514925ea8b0f0c450649472b81cc8c0c433dc1aec06464645a14501474249a19fc86814336019c41aec06c127b105d842f001848184c078903e0817681774064a03d426c5436348a9a095511678d67231a8146e0a3a0d8987d282a401448954c100112648fff0d74a11d811de0478028a019191aec8d77435e235ed0cd80cdb066f019c419ae0cfe067581a701a8e06aa034d035bc0cfc0816449f21708153c8622424a221ac12cc0a170597010c80ac80f2b422a04ad0162c3e6e124c8cfa466f01a681ade0a9e431121428165c0f3e4795a2da835ac109a0c0fa1b5935a486c902e211128b0ba2e6898f4408d254c607e0dac90d5436482e1c88943ffc19168d76435e219b019bc0cd7033b034ac1a7406a406ab035bc2a8c850a050b82a2c148c847e047f81204308c8b9702309a6682ec268950a140a17054d02a2c0a901a5942f001848184c078903e0817681774064a03d423cad354416851917093247ff831a80fa48b6a0d3d219b019d40cf70693834dc1a8c06a9035b014590c4484760477811e0165c05c2022a06a1c127c907b467fa23fccb2c25982c02847e0b0b81a590928909a066d84ad019b40f9b48ad0159058b43ffc19ae06760695834e80d480d5606b9866752c020a3f45cb823bc25920516423081a5119b6067c0495245680ae4165a11dc095a4417092a82ec21a010d028cde03388356c0d821149178f04004499217612e68064c435f235f91afe86c143360336c19bc0671067b8349c1aec0d0a034b019b81ab606810517214591916862e0477811e0341e093e44b3058040f480f4703cc21e39178e88164633823ec0f4c849445b5010c822b4084707a5225c9167605ca0b0b82eb92b02607e344668663410311a2a8c87a8435b235b90cd80cdb0ccea1a5014de08ef0a2d1a15433601af82e6819321ad406b606bb0191934148cb2233705d8477f83bdd0c5c0634178f062e08cda54c462541001126485d842650265c0998099a073783a981dfc0f0f04030202c177c199944a7867cd14b60ef64b9a19a68b9a19f182e3066182e20671833da97b633bd09324779a5ba8237a999f48b3824f90cd81959067b835d80c8c8c8b451504d504934672415668dfa46c5037ac1bdc05100326224c90d7c8d7e4360a19b019b6067106bb01a580d020c8b449f23198c64424c914fe19a61ded050a02a403bcd0ef08a730457866f0326412c908d888f7303b0932435f235f90d82866c066d819c41a4e0d76034b01a040a2c8c8b449f211d818cc1601025923bd91b8c8a7f0270998f8326235f90d828cdb033881a580d02666a2dd4116727e10932467f034ac2c0224fa32c8850a0545815201de687784cb805cd0237c0d2733110d8f33150649437f039682ffa2ace0dec06f8318b09324326264891afc86c142190336c0ce2069603408145911de048e049f228fc12cc0ef644a72138414fe0dbb4c1c836281bf42ace14b60ef64b9a046f50cd80d27028b2193132448d7e42470336cae9465092e68195a42a4819310d828a5b033883bd90d02656632a0193212648a6f08dea24f90cd8047e067b835d8295e249a126486be46bf21b050cd80cdb03388349c0d2c0681052d83bd92c0212a00a2d19270779a549d086418b50b9a193a8657a2a1c559c5ba822ce179d4597062a91514064c46bf235fd19b60cde034804031116e04660c12a2379166611160f0509fa0c8aa62d508641734032621af91afc86c143360336c0ce20cf706bb01a580d020c8b48b3990d8b9a1912865b81968971463f914dc05490c6219088537893e849924d480928893e4b0093548c5d01e090c988d7f466f05e750b340b330c1298c1853f98c68c70063ed2dd4459e318863e219169121189509324c5d01e0931d411bd4336033dc1a660d76024a22a79191684b6028f1841821905e751666059a0c12a55cc19bc0ab3434d014f054f42a7c318810ed46c781bd80df016ea08df18d58507228290c08187a12648d2706bb0322d18cc064c46bf2336c0d2c0510028b223bc127c96010c5b0ef682708144052542cb8bcb4459d2d7e33fa2e6811bd4336033dc1aec14af12550b87175f110804a72150821f8592a09c2292a3040186f42e9062941de697f408b3862a9151405b8093f07808b9a04fc111de051648df0d2784fd061f031188d8a06dd837ac1bdc0e3604a722598312c0ab3437f2363c0dd8616214dc173405b503c1d0c9897740360a61050ce2068122cf06d406eb037e8156687784b9a02da81e0e9774077b2138409dc9839027c02539118e11b20c928a9f02a102a18129c8dbb4370236281b2c0e5e0397032bd0cb05e563096974d46c7836380dd806f6037c01c7030b0854204a7236ed1b1406d4046f2237d118c05040b10082b846f2237d118c54a22d7e1afa176485100b9a02da81e0e9774077b2138409dc84f14525217d80c0017ba1de685b803c025adc8b8c1388505424c91aec92ee4336023bcaf0419310d7c8d7e43360336c1a660d32053f0a9e85d9236ed0dbc8dbe46c501b181b1e0dd6037a037bc0dec071c027721440135609ea0525217b9180c282e30442eca19ce068c04e7887a837601c70a9c416e0b7cc23792c6008c610570542046382acd2c8c237a199c32be2fda088e0ba105fdd0a12050a0779a1de12ff8094e4b4d81508118e180805b9892f8324a1b691b6e8d8a06c781b901cae06fe04bda2acd1736053a195f0dbb46c501b6816e61773125f15b80b9122dccbc4c33f92dd4866c035b035d818968cb20c8d093f0bf0240211cae8e5a46c50363c0db40d8e0bf0a2228088020ae16e65d862b7017d90779a1428111c5c8a1cb41557216117c2044702dcc2f38092f436d236d91b6e8d8a03630363c0d8806f106d581de114e608af023622acd140c08c604f9a26a8415c23e82eb8088e2f7106c446c7236281b1e0dfa0858212c4559c2dccbdac1b88259429cc3bc45e702f648b2e2ecd179d454581de114e60ab3453f85da41dec8f07451fa5d691a568696459d019b019b60782435b035f80c988c320c4517342f2d0dfa437f236281b1e06c406db97618b5f91bd88dea19b00d6c0d760625a1919185c062c0cc306494258829d82ad22eae14ae17340bb9824bd0db48d8a06dd81b901bd60dee04a7214400a8417780783a2e68118e25ee2ee80ef64525a31988e1c4708b2e423e82eb8169a04a7236ed1b7c8d8a06c781b681b1c5cda0a780a7f0b438ef68bb205d08baec24fc2bbe155f0497a12612eb808f310570a572e95090b2e790a861567064945b78585c105688f3024c258bd0db4905742e3036280b985662135413ba1b560dbe2b0908c7129d10ed46c7836381b6e092f424c223d82e7a20ae2010872e46cb01b802d4e253a090c5ce61dec8486029503c1d11f4090b2d2f082b447b0498862d85bf92e54191a15b60af6469fa33781ade312a0c8c851846bba336c34a4217810b4283e11bc88df44630231caadc3bcd2da28b2e0b87a40211cae8e5a46c50363c0da806da06c705be8125e8498446f2237d10b4083b105716fb44b305be82dfe094e4876a36ed0dbc8d8f06c501b181b6e06d406d3024bd221c237a08f4558214ae0c5b029c0a2e8b7c22ddc0b301e02126496e60b75024f9129e10ed46c7836dc09308476032621af90cd80d272d850681433881b0432642dfc32e424c914ae0c5b029c028b91a4e866c067f034ac127c894f0876a363c1b6e092f424c223e82da68a7a147f0ef6447b1027849925aec189486b646b7219b019b60cfe035f01a50127c864c45390295c18b628ba14ae0a6f0a2d08b211bf066c035b0c4a836b254cc5d7c14f808c009fb48c18c4a835b235b90cd80cdb068f81af80d2804fe454504af451741ad91ade866c066f01af80d785a7220108e57472d236281b1e06da06c702dcc125e849844839046852b93d8847d0242809080f07477b2597118d4111b0a450649425d02a1c125e86da46dba36281b1e0e570719032bd170e2eae2cb88c6a0aeb0d768200235d90d788d7a43360337819be5996080086b646b7a35c90cd80cde03388335c19fc0d3f06799661884a0bc7826a0a32827104f18423082b8415a241c08c825ee09c2282e138c17ba11f40973052321360507c335c19fc067803500205920f2154f057d2213c234414a818d4322e2caa1e5a215a1b52115c0591495a88df8b18211581b54907513ef05840b2310ed46c7836dc125e8976025d02eb91566871a46cb0dff86ff21b2436b431a82d4c2ec9160c963e02fa05ee84bb0bae85d9216010c022c1a1af4191a0d888d8e46c50363c0db40e2f06df012612bae2ebe0bf0187208ac237e0930910d2161064946dda1b791b1406c606fd038bc0df80ab345d7219982a2413b92274139a083c13ba0d888d8e46c50363c0da80dbe046fa22bc4a7419251b1c931e46c7817301b7c0e5a08582555c4a7455d8200410010874579a0a1c1cea1a360d1f20ed093242988334854f4100110ce086f102d15b1102d047e053d8a3f86eb21bb11bb48d8a06c781b241cae0e32085821ca8aeac17610bf826fa19de8cf243360337c0d7c0d3608368a9e820022059137c8cda466d868a888e89d2821b081682002205910f48cd743360ce6867f093e8362236391b140d8f036d036f82160849844af094e888d05208ab40bae84a721730aabc1a5851fc286879f413a1080085d844d9841cc178e9542102d093243562356d0cd80cde067b81a00addc2acd1bf48dfe46c501b242aba06d611bf093e48b3823f824a4286c3bc434692b10125214361e4a0bb0860906078bc7822e093e8677a33cd0cd80671035f035c8acd42ec9133604ce09dd08bb08d105c62b4712ef19fd0d8f0e390b9f175706494362236391b140d8f072f039689f8c55e8858441b4625c363c72d4395c657c16f016ec1dca143c2ace2aae12ca0c92894e425e02e6c11b48caf45c508b682b1081685cb097286c50dd6847d8816866f8cfb82708a0a856f0816830f0a0b84a72231c46f41840278c54cc36b4237d256a2c7e173e175a08b02c7e205c858046c7870685b3855a92464456a10e4086a0919081686fd237f91bfe8d8a0364836581b7606d6038d10208a938f3682e60caf8324a1921191e865e03320caf84ad093e866f01af0645c1261221a40ba1b2c38ea0d880dbb0415a22ac4a742acd0a8232be0b8c32be11ce0474024b228781b6e8d8f06d588df84992130412fe24fa14bc42b20db48d8a1bdd1057125f0400496209ff82ec2184862341659165e2c1e134c274a13a48cde0d19113a0bdd0400424a224a9259254c20b88253a21ea312e09e4913a060f05ee82dc015a02c041b24719c2e2c88b42cbc619c11e040b4395d1cb48d8a06c781b501b1c08df4457082b8200224c92a0485460a848545d08100897022603a5c25e0866c06bb12f285d7a4248657c30682f74459d19fc86814336019c40d6c0d760360819190bb08c464309115b85d722e684a7410010bb089970266039bc22ce909619ff040042ec253ed100c080b02ee02ef8a44c176129a814df0a7485335184e05da05dd03119295a86b646b7a19b019bc0cfa024a224a911dc52aa08008932444b811301d2e0401020204cb02912912224cb04004499217610c2414cd444b81130080204040996049aca44c10010bb08ab6040381018176e05de27cb040048b801251125494bf4477048c8102c8428021304d490cd80d1f095f09fe8a5ba52f02586279a297289e64a588d1b89f604afca59c52ad296413ec0a56035d88ae452a90cd80d7605150646821308168a5293c0833614aa88ce024c919fc0d1f049f214f88d0410010bb0880b0203052550c240c46435b235bd0cd80cde06b9833e80d78049449648c8b82ec22f1d22e006ac46ad212510cd80cdb0240023fc1aec06ba2591040042ec25129156c147e09e02265c09980f0f0a0625044a3dc10010bb0880f27c1040042ec24f01132e04cc07878503128d094700323232c89a9c35d91aee866c066d81af80d38064c46190aca8a2f8312d0d6c8d6f4336033780d7c06bc27b10c5b0c8d08ef0977024a90c8c8cf7433e219b019b606be034e01931196614130ac9064646bb235dd0cd80cdb035f036180cb819320800893242ec23ffc27ca89970266039bc1ce40754077d03bf81e140786478781e201e2e140c44998504427de8a7a0a19219b09a9424c919ec06be03262316c0c8c8d7746bda4bb919b60671023b025581b0c067e032e212511864090643c122d38170c1418099b81e01166e5056165c1415097c878082dc02b2c98a42cd8166649ee12648a8a0255024a927e633de126493fe0323235d91af6866c0338833f81a3e067e049f212510a7c096b13f7093249fa824a919ee866c067f0347c127c853e09fd0c5b051513f083360347c27f41984657c4fb032642a7909fc91821a670932435f21b050cd80671069981a049cf410010bb0934009eba10201d2e0bc743562356d0cd80cde06bb035fc257a191a0800893242ec24f01156e13b942be21a791a7e86a043360337819be0cfe034d033ec1af4092a432324f0822f824fa12648933254b040042ec2205919ae91574336018488cdc10010bb08fff02ad015701d0c0ebb07ab83de80f7c8f7f03e003e1c1ee4937449cda18b0273e93a526a70a6f153d0cb202dc0466908ec1342059787ba862d939c849f214f854f44d80499424c90c8c8d7646bba1af11af692ee43360336c19bc0671023b033d819fc0d1b068f81af81b0c069a033f012512706093e429f11798499224cc09540956054f216e014f4064c448321971169c0c3203dd22b2c170c4c5226c8064646bb21af10cd80cde035f035bc18968c2e0326230c80f748acb02648112095dc24c90c58135009a9846f50cd80cf706bb012511916864c4360a19c40d02093e423f023f898c446f819ee08ef12550cb306590312d0b700d6e46b7a336c19bc0d47067d01620125487ba423b02b2c170c4c1e1ffe0b2e099684cdc267493380f7d040048470816859d8f7282ec22bed25f8869e4350218480cd80cdf035f035e88ae44be497fc17610bb40bb60317019191aec86bc4336033780d7c0d6f0326230bc62341440525c1b111b1c8d8a06c7838bc1cb441460c98863646bf2336c35d44c3820b610b046c78387c0e244c221b768dbe46c50363c0e200e1f059f85a482d324b310e20904020b7064645f3a35dd19b61ac21ffe0744459d874a857da43d0625c336c6a3c166022e290f415f7062e0c8d0fff02e0814e032e449948ccc42503264347c4ffc19b035b435d91af6866c0338833f80cfc4b9a22c8117008b3892a82ec217c80be0064648908c4b869b8aca8645a2ff91aec866c0d650b8605b5042c11b1e0d8e0415a22b811be86d4436b236280d920e57071990ae83630db28858216991b1e1c4a11fe4b1e0c6c322e090018da0cd833de214236ae109c13fa2338346e129c8ab3485a8dbb83360346c4f34316c3264161058f41e410a1c08b205c30237d0b2490bd1b55050e04590237d0da88daa46c501b181b7606e2093e094e88ce0cfe862324484323411f849f4363c6c744a8d19b64a8a1adc45c612648cff0477893e82002176124f08997026603bcd1e1e0f16040301770177c117f0645a19192308115b062321ad91adc8d6f43360336c19bc0d1f06b981a701a7e04fe453d016600c6c8adb05650af6827f2460068fc2e2c259433ac1a0c08aa12b504004499217612378124644070225c08980e7743a70100423168bb30932a35d90cd80d1f04ff226cc92d417611916864645fd827f91a3e869043360336c23368d7e22b70d7646bba1af10cd80cdb066f0347c0d2206be034401a501ade09ff462322a2814f4064c450f832c809a828ba1264922449158462d2464115a449b845fc0bb08fff0645a319c17f41172433601a840d480d56058382e5c8b9c335d0cdc866c066f035d823368d7f22b905d8462703b480c8c915a46bb219b066bc1761241a121d08c5a31381da412160c8d0400449921761177612104238845c0493c35d91af6866c0338833f80cfc483a22c8117008b384948200224c90bb0847208f10462d23c08bb308fc219b019ee0d37034f035d819168bfa08b2015f122ce092a420e0aca866b833f80d7c116708b8024a922b8893246bba1af11af48cdb066f0337c0d38069a0350045e0127c84b6054f232dc32641761189c461e126485d848c5a2ecc2388919b43360335c19fc11670623245c01adc8d6f435c224a919b60cde066f81a701a7e06bc069b045e00c8c893e432d012d854f446fc6234322d0c988d76433606be835b219b00d7c1932126485d843090309c1d2e076602ed03cf9188c86b646b7235bd0cd80cdb066f0335c19fc0d1f034e033e81a7e115a08b38125112549178049f212d812d627fe102c88fe0477093e833601ad8623445304954176113fe8d1f4348219b019b606b606bb035688a7c191917be2f1e116406d411bf0458129d05d848c082f1d230c117f0c8d0c5a03262460035f41ad90cd8347e0d58866c22e506bc466f035bc8b8c14f814542a7a1afc193212d641d2080088ee040b22b28085215f20b302c9a0d6c059818950cf7467d219f90cd80cde033881af81ade0d7b22bb09324260025f849f433f90d02866c033881ad81aec06c1062321919196419320800886b0439881682ec2335d0ce0866c033881ad81aec0d5e032322f1d17be311a19f48cde06b78c46862d064c866f0d5b84d50a7785d922fbc8a0c100110cc086e102d0bf20cc304ee4505227a84f3c26b853bc30d8135c27da176484f2430104ee83560bc785d9244b40bdc89c60277213c513540bff04f38a0b85d922b5809ac059042fa04f28677a33cd0cd80671035f035c8838c311921e41af218ce2f1e170c0584163f0cdf1a35066c1aed0d7643360d2b8324a30fc848430dc330c1b5921aa86c905c5038cc5d7c363c1b7c253a12e6236a10b4232a1b1e36de1764860005ff8cce821608de8324a36ed0dc08d8a06cb037e81c5e072e0559a2ebd175c8b8a2179097a085da2acd17140dff45d7a365838d42be91ade8cde1a7f0cde1adf05840b211040129d0f76445907918324a36f80dfc0e32072d042c1129c8bae44bd02e6c15668660195f0796445907ce8457811607934432811be86d4436b236280d920dbb071990b28324a1b510dac8d8a0364836ec1cae0e3304a7232bd17362eba10ae42660cd80d1b068f907486c78dab85430caf85d922aec157c0f7645c582ebd212e2c7e0d8c385a0ccc32be0c928b9b04bd032bd15668e5746c50dfa86c78e3285cd8caf84a7212f05d7438c81cb41008175f0d8a1bcf0bb244cd839cc1d54077e078581db1143c088e0817213b91b1e1bb208008932440b224f9109e097f08d1087e0443882b82b0858988390e16866d81a4027f4356d19bc35fe1cae8d8a1c5f0cbb187504d40a2d05d8466ba42208364176119fc906643360184880cc312920e28a8e06bf21b0119b60cdf03480347882242428150e25ee0800900512650400421a104582c30b0784f3100c836306f184f309ff84d904e88363071882ec2311d189486120334064c866ba19b90cd80cde035b035fc830433f90d02866c033881ad80d82064c43340c4a849923ffc0f6424fa1314098e129d04c1022888d2836d236dd1b140d8f072b838c820102eba1764860e030605ee8499224ec326419a0185e312e125e84984243023d8415c10e040b4279827f4237d129c86d446c50dbb85e3a20591abc86710ce10bb244e5018081056883f09e50c1a09e30618188f0d8a06c781b101b6e082b4243092f872d04020811c36dc0dd81027424c220fc277436381b6e082b4485892f86d5836f81c6408df446f22eb9175e84bc0258094e86c506c4835b0c478296030584e9414e00a502a7a1bac8dda46c501b241b7606dc04a721210497c14284fdc271c415c253908c420ae2008192608d8850113e71002102d0cd303350caf8337233780d0024fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21832 25927 == pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21832 25927 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 121, 123, 126, 131, 145, 155, 169, 180, 193, 206, 213] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b63 b65 b72 b77 b84 b90 b96 b103 b106
