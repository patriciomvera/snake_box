import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 9346855575561) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 31337759301641) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455598217))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 112434676557187077582389332)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4309327)) (.fork (leaf 4342095) (.fork (leaf 4276563) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x29723ff91ffe608c44bb01cc40ea20f07078fa1e480f2b7d1e122e852e47ff23ffcc1008462024901cb40ea00ece43b481db2fa3c14b914bc8ffe47ff981050a2c0739073b03ad80f0a07c207c303e581f2e87cd03e701f400fa2604703e2a198409ec0a5e47ff381550bf412b5428a01aa51aae8cc60334833780ce806683027814b91ffc858208689812ca0aeaab077430a5e47ff226b80a2805823026a41e9438a1f22c096288f618f059c2954b1a311675415e0ac20a5e42d3019840a284643b4ed0fff2fdba1670c078a1010f210fff301ca842474743ffcc06ca1001d9f052e47ff380c90ff17cea0a5c8ffe47ff980ad1f6e87de03f0df478297217091ffc8fff2fdc980690b980c3b03e901ff1bc0489e7027a013d41ebcdfe202d30fcf87ff97fc01fec0ffa03a301f301f6c0fff04d7180380fca8fff8105052e452f23ff91ffe0561028a17fc88e8207ac427a173fd256a86a946ab2355d198c06660334819d00cf2066807ff83f7d1ffe05a503bd2469023410ca213ce5f78b9ff052e47ff37db40a5c8ffe6ff0a1ce81d2e5e0244f3813d009ea07344fc521586274414b91ffcdfdd47d35f47829723ff9169e5fbc42b081688bf9e0efa077b17809bf1009e7027a053de8c0414b914bc85c247ff226b80a285fc347fd81710171e5d9f427a5db2829723ff91fcc5d6544f3813d08e821eaa231a5e0242d307e887ff8844c7fbc14b9170c8ffe6fa817e950baa05d6030001d281dac0fba03ff17cec1dee84f622d803f39b85171760a5c8ffe6fd0a3c7af9d414b91ffcdf9c478781e5af9b41005bf248416075d81da80eda5f3b21cc03afdb7cf69da1ffe5f7107fb01ff01ff40e8e03e603ed81f6e5f3bbf0d052e6f9c0ffe829723ff91ffe04f62e7fb7df50bf45b236e0707e587ff97de0b64687e56f9ddc0e852f23ff90ac2058209608d79d13df13a20a5c8ffe6faf17db11f7f7d1e0a5c8b8647ff37d81175c0c3b07fd813d88b6007e86d92b7ceee11c14b9be8e3ffa0a5c8ffe473d81d240e98074d2fa8a13d809025f532e2f0e7f87ff2160af4757d1872f414b91ffc8fff022481cb00e60074643a403a5c09ed780a0a5c8ffe47ff97ced1cf60ebb078781f641f6c8fba07dfdf398a7bdf35827b5ea3827b5dc2827a817eae7fc13daf87c46340b848fff2f8797cb0be56860003a481daaf86c1fe2f51c3ffcbe50df251d9f0fff2f91a3fdd14bc8661be1d0a5e463723ff91ffe5f0e4330832fc0cbc0ffa074701f301f6e064847272361c1b0c45b007ff96c8d4ab01f961e4d4c9a24a57c1e1f3c0fbb07fd81710171e5db21fed052e45c3231b91ffe5ea642ea017540c000604030281818181c0c8e064781d281dac0b9f02e9019081feedc682e7fa17d8096c5eed22770fce82972158451480a5e683a17b557582ba382b0281eb9525e5a9652ac235fd0d8286c0036101c841bac0635431a218900c525afbb4fd5ec02f5a29561111c0d7f46c321b001b0e06fa037f01c480e4205c142e0218d50c68deb742cb097dc0ad285880aab0401452f21504a7fe8d8706c3037181bfe255865695eb452ac37ac8f37506017f0b6c4e4ab0844406bfa1b050d8006c2037f01c481bf405c143f8a1622724d7a8c0a5c84b6bd3d0fff03a281d981fdc87fabc050fff2f4c21cf80ebc0fb743f0ddd887ff97a410e9a076e07fd83fe989dc5bfa0fd15e856f46c398a819ddd882e123ffc0e92076a07cf01710171e5dae1fed0fff2f37179f0bcfc5dc207fb16cc83f2c1d24b66439fe0a5c850e2f3bb77610e9379c61ffe0e8e03e616c8d0f7cc1840fcb5dd8473fb4292d3b4100509188fff023302338119e0468049b024dc1d9e876a075fb73fdadd65a7642fb010d4b22a5c1e241381d55b7c25e3603ac379240ec28ec6518c016b8153c058c4707a1c210d8006c2039281c8ac9e4e8e0bc885e4114b524a4ef0241989198c0cde75070fff14af178f477182cee11dc30de475722358122ec6040aed50f0829722bec160c07615d1c0ea0d8c0822b01dc60337919be867143393278c198c06640667819a40eaacd6c0331033ec0d6c06bc034a0359cb7c20758428717811bc1e88ee186f23b19438a4faa43120b1058ebe3aba0b848ffe43b2312a49f5486242d7da2f3c0c5885ce430893c194af10c9c757577e50e88076503c701f640fb40fef03fc90e62db2c10010a5c8a5e6ef1210281cbe0e9f03c203c380f2207942e0001e21b81a0ede4a7b819840b4c5c1b6d3b214384ab0a8cc0f050a5e6eec21f480fc00661052f21450bbb22886a0653b1320f50400448bb770908100896039d039e81d1e5cff42fb177241cfc8a5e428a16ffc3a141584a4560a5e43972510c097446950e850a5e42e137675172c076807cf03eec0b880b8f2ed903bd90974066105a7814545cf9304e09025dae03f32169ab15c29790ac20661052f23ff90b0414f72ecfa4a44864684f82ed0241e9438a1fc25111304e14bcd44e98290ffe6ecb21d681f0e07c422d8170703e3429791ffcdd3842b097554bad85d6e2e7fa4ad50bf406a946ab2355d29ee0cc60333019a419bc06790334175e90eec866105a7812e8982e858209612956852f2198428860a5e6eb8212e8169e4d6544f7813e1ac5c297925856ef20800dd690b85040042e1375950a88054605470171ae89d73fd256a86a946ab2355d198c06660334833780cf2066808d2046801ffc858219fb3df582002245d14bc8ffe420482318118e0eba2e7fa17d8256a85fa033081aa5198c0514033a174f52d065604457d85a098d66cd6aa0950a5e43a72a24c09741d2f9acb5d2b475d03af914bc866102d301450b4eca55846c32789c1b0e06d89f115d2842a216f903ea574981f4f6f1eb6c88400452f217090a8a0546054702a3c080805c602e4819840b4c5a76421a8494814bc85142ac4a56187d3a29790cc22490052f23ff90b045d0703baa12e80a2a52049acb052e425b021fc14bca557028a13e21438a3eba1ffc8fff2e36973b508c4072c03a883b3d1dac5cf422d80ebf82b0971790a5c8ffe425b0fd6d15ff5bae1ffe5cd6472f83a7c0f080f0e03c703c7d0f2407952e0001e210b4c5a764297229790cc2088f076f214504ab0dc1b66bf41fd85c3231b91ffc8fff2e60a17500baa0c8e064781d200ed20ff76e64116c07e741584b83205a6052f2198424a4407f4ebb0fff2e5803fe80e8c0ece03e603edc1fdc5cb626bb21586e30535d91ffc8fff02d401de915ff01feb952874403b281f680ff45bd042b0dc6182002245db8fa88c60463811900922075a075d01db014bc86612e4ca16700b4c5bc11d7d0ffe6e4703af9b9224d6803a722bfc951758a615f60b062dcf0760852f23ff90ac205822e4137215a0828762453fbb06852f21d39097540d614bcdc7e03a721456cbbd2a2ecebc3ff9b8e43f4f22d81718cb7b2dbd8452f2fdc0b7e685151df55c6f474b8169ade8501d40b4d6f620802848c4413024ec0e636f4618dc8c8e064781d200ed34f3ab66887e1b7b35be30fc95b236e05dc0eae18dc3b852f22e1918dc8fff2e24171050c0a0c0e06470323c0e90076903e7017480c840ff7425d02d38b82cd3ce2d66dc14863723ffc0c880e9703b601f44b8763feab87a874403b283e5ae08c3ffcb82b69dab8688b4e2e1a9709cb4ec87d9b83f0544b845077903bb0534ad3b4a0fcb7ce5c232e14170acb855703a111e1dd6b844328cad9b088f1def048c449d83979169d69da111e3bea0e7c075e03f0dc1383fd5c11a6c014ad07ff43e1edb2415840b4d6cca1ffc8ade02c0db7a9d60c18085a75b31856f5b2fab1422d383bb43ffc0ecc5b601fdd0fff9b0b0b4e0447da76829723ffcb646dc01450b814380f7ca55846c3335d1466453ded994158619042d1cb488a55846c3335d265242979170c866102d316fa1175c5be62a990a5e45c3219840b4c5be845d7055311df4da764390a4074e5b56f92db24223c74f569d97ee81c860b4d58a21ffe5b641fdd28a64377237790d8006c2039081c580e4ca30aac515b361ffe07e543ea03f380fc80ebf03f45bc783a55bba829723ff9b78c07d407e701f900f120e7e027b05352b4e414b91ffc84f602c10cb5996bc1001122e88c6046390e8d449c1dc513df139a0802848c47ff8209c08280449049d01cb41cec0e8e43a481d300e9a2109029723ff909ec12522dd001d05a0660e7f4583158a514bc8661a28b0ade2275db7a829722979b4ec84352dc4219700a640a6e029c049391ade86b84663019900ce80d1f048381d395ca08515265887500c304fdbd09020a5e4330814b914bccfee025b158a50a28255854660c6590a1c3abe0918db4a2db8a12701dac0ebf602203a79169d6d0a18dcdb6a464701d281f9c85a620225b5eadb3a39fd80896d46b6c687fa03f22169ab66d6d84b6836c960b4c53520ef28b4ead9b0a5e45c3231b9b6385b4242ea01814181c05d2032103bdd09745b41b661048c449d81d280e9a0e5e45a716d06d22414b914dc048c6da0212701dac0ebf42d3169d9086abd8ab67a0e7f0a6a5b348246229790b4c5b34449d81d280e9a5a76428a4ecbad8e16c7a9e753b2ed3b416907efd6b34170c8c6e6d92a17500c0806050607017480c845b181f9d56cd6d3b07e887ff83fdc1ff40fee2d2207e583fc01feab66c3ffc0f988f9f07d358fb852f23ff99acc0581028a014b914bcdafa077ba12d88088ba3802fb019840f4484f8029721e890f728a1f24f181eb9b53a5a7d07bfa18d10c6a8629031211812a46412310a5c8a5e424096b38b5c085310917313d90bec06611957018d10f4495070a94332940d8007ae46d7038fc73c45a9d049f2122911ec319a14bc866105ff81e890802852e4a8381ee5b52e850c0a9423dfd0d80101806bf826fd137c84c520115ac514bd0a5e457d8eb05160c4d662d4b03bdd144f6b1209f01e8a0a5c8a5e433082ffc0f4484f803dcb6a950a62122e665281eb9717ada7d2d4e8361c0c6886d806f781c341c4e07f16d54a1b05306606c203900c668200a84410daa86c5b4ef052e47ff36a5d0a60050c07bfb6a7494e61eba14bcb8bd4294013441b0e0dd713bf4eed7299052e452f212d880fec6041d1c017d80f44c9e303308145075c684f803d7218a40f72b8bd450f8361c1bae5a7d031aa1890a918281c1eff04014390a391d0d8006c506bf8371ca74c14b914bc8b86463723ff91ffe5a44461d818840c440646074b81d340ed8076e03ca81f441f7e0ffb07fd213d8b4a88afb2d2c81450b4b684b674a10a5e6d228efa852f212c814fe04ba1d280efa852f23ff9b49a84b2053f812e8b48c3bea0a5c8a5e428a0e7c41df484b609293a50857fba509d2039f387ff96350b46e8516073b03ad81f2e8a5e4330941684be48d8726b907c882e123ffcb44a85cc02e683a580e980ed703b681f480ff8918d2c7e2361c1c9c100726b4156e43be414b90b848ffe47ff9681d172c0b97074781d240ed40f9e07fb318141fac84f6052f219849ad00ef66ceb214b90a200ffe42bf168244be48d8726b907f0852f2289a801414b91ffc8fff2cc12197019740cbb0299014d014dc0a6f029c049396e840d6f435ca35d9198c06660334819b80ce80d06034601ad00cca0d56067b167990e740e77075b963ec3e6410010b84d9986cd2166b8b3b28977025e01cc49ad00ede6ceba21f826cd66e0b3aa0a5e428a52a9ace384cc0b3940400448bafe25118c046403ab26e753cca1896089232d66302d8ef8200217091ffc854502a302a380e780e7b03ae118145d3407d543baa15f810fc8a6a14bc8a7f2b02366cd1cf736fa4be48d8729ffa11240e5b4d9214bc8ffe423101cb00ea20ebb2c89212e81d3c8affa6750a5e42a0829f8135c59992ccea1d46954d4aa508c4072c29b2d8d9875dd2a9852f23ffc0e8c0e8e076703b3c1e3e0fb605ff814508090d8fc6b6b8361c0db0262f07ff23ffc3368595e03bd2160699d563b8231a04014246229791ffe59764413024e81d1c851404d7560487ff963e0b2b40ece076783c7c0f980fb604d7163f11b0e06d80727053dc4b12404845ff866d03512595e03bd23ff90b0249e3aeab3790048b212296d66db2a0802848c452f363f508c4093703a883aec081a0410024a824bcb27407616ca5229fd431d650d200e8e4e46c3837181bfe0e2e807325f246c38389c1c9c0bff293f03b190b5c25c47ef10a5e45c323ff9185c0ade2c8a212c8150c0a77053d829fc09740e9e6022216049acc3a380d022361c1b2c06cd03748375c1c6c0e3a022b16454ac0a0755445d91810a2d48ea7431214a14139e85e4b11328a50a5d0a5e4330829790a280b8652f924fd01b0e0e270727044e10b808bff091e22b5d0ad893cf0390a26f9137e86c002fa01795435563eeb164361ac7141d680f080f87ad9b0a5e47ff81cb00e7407466af8029794c06540b14bd28441ffd0a5e44f38150814ec0a7a053f02979135c04f807330789c1df763821bfe0e2ead7b0f37075396370a55298c61ffe0e772b4b07cc824623ffc126e0ecf4a083bdd8200a12310a5c8a5e47ff23ffc15f6584f423101198119c08cf049b024dc0e580751075b03aec1d9e876a03b68103408200495049782c180ec284f626b3162bc0eaabf53052f219840a2819b424f1cf1e852f213a013de0ea74297229791ffc8c2e1fac9620109640a77053d829fc09741c6f474f2361c74704604203fb5bac1b2c06cd036c01ba41bae0e36071d03ab908ac08bb27d534a14143e062404e7a1318b10486292a4601d6109a20c5f0318b28f9437335f0f66c245d0a5c8a5e4637361441d3c84b61d1c1181080fed6eb02fb014509af41a010d0233e891d5c8d87050f8389c1c9c585c42910295c0a505744432421d6114740c9e28112249d16fe8cc6045b3a84852f22a1d0a3857446c2981d6109a2050860a309bea8112331a81342979144f5aae0802848c4297229791ffc8fff2be721124089a044e044f024e80e5a0731073b039ec1d1c874903a601258093006610583140ad0e828624027b1359817fe05142c149602d14f605410d022361c0dd20e36a50d052e429b029b80a60580c0d022361c0dd20dd7071b14a14a144052e452f22e191cce89ce4273228fc1cdc85e4028601ce125024e75143721cd51c8e9ec99dbd580714bd0a5e6bf383979b00c84f81ccf19b40d02224591b0e0469037481bc81c6c52852868a31b90a380c9f0290a39b909cc84c0028021a310d1a8cc60332033bc0d080d6f0358848b809c0124e1c398e721437c14b9096c407f5d1c11810add649e3039aaa4bc1ccebbb00d00868110e708d87073721ba40e200e27071b1408973408cc6028e1409aba2412310a5c8c6e47ff23ffcaf7a8516028d028d80e74075a03c203e1c0f988f9e03e9013dab4b42979af32866105830145014bcd79e44f38150461fa0400452f21709af5084bc04bd0397c1d3e079103ca13f243c542979401057a243ae03ef89f0c1f565cf80a5e553c0789eb66c4634af3687d0a99d4d6566bd107a8297229791ffc8fff07fb01ff00e8c0ece078f83e5c1f6c14f7027b15cf509640a86053b829ec0a8257826b7581de99af4de421ffe577066c00fe250ef49330603a2de411aae8d87036d219a41b1c066803940504c9af61a7d4d850ffe47ff82ffc9af41a890d022de401b0e077a437301ba41c9c5755427403098116e47e744e3046750cc48cc603d0233780d6008bf461ba1142310c10051ffe07ac557c818d50c68d746438aa1b000dc209bf44df21348105e84c50f410fff0faa8fdf82972dd080a728d2646630198819dee85e0a5c8fff219621204096c26312b7595ca115bc4d662b96a96251c9c8d8714291278c3d643ff9185c1a0446c381c182c243ffc0fd4c07f66c0017d89af4571f12c492972b8bc3ffc1c9c8e4f46c381b141c5c14815d4287a08297229791ffe1a010d44868111b0e0db70374839381cac56db0543a14881ede87a06b8001eb18fce919d60d2a19891475020609188a5e46372abe414ae0a562028818d50c90893e45b38193808aa406f44e72253d098a04ee0238a26f92832367a0a5c8532029a029b8249cb74206b7a1ae51aec8cc60333019a40cdc06740332833da99d429790a38053a20a2c07f86bfa36190d8c86c006c3836380dfc07210727038be01fc123118dcd69c42d4816a80fc8d6a22b5b1500d0e248e2743600361c1afe071506ff8297951c653d042b6229f8535885523a5d0a5e457d82c180fd2cd662b5201de5144e56a8452f213e079fc24591b4cd4c3773b0a5e433087d5d227506ba090249e3ab3b55f8458301fa59acc088f2b1507798246231b9acf8851a051b01f19135c052e452f219840a285682429b15a2dabee07745fb7567e852f21e9913de5685425d156743ba4a1a54ca8559d7edd0a5e6b2013b2c0ee884ba12f9a869829722979a79c562c457d958f9acbe8a17029b014c0acd8851003309591909745650982f0a5e433095981090204ba26b2a29d814f40a5e53b42995009f13cdaac55591a14bc86612b2d21204135d58fe14bcd646425d014549acacecb053b029e8769e85f6ac9f4f744ed10a5e44d70995009f0052e53b43412dac8285319e790a5e428a141b514bc8541a697122e6fe504812b015584852f226b8ac6206610297229790a284c175793213e0a0a084b62b02bad3852f22a1814fe107a50e28fc684d7562984d71580aacec53deb024100514bc8b8647ff23ffc0a90054902a501f100fb40fb7440f010480ba00ba603ea358380eec84ba04478289c73ac8581052f26394250d2ff2090209ae2aceb58140fac8b06052f2198477449b3aabae3ffa14bc8661a55355b9029723ff9096c55f747f79575c0fd28b061ff2afdd6a01c2979aba455dc2af4b57bc1fac8b067ee50a7fabd90ffe42c095380990c29790a822a88a7ff0a5e433081450a48e8afb05831278c14bc8f3b427c11f9d9f1084359af50a5e47cf014501ffcd5d642c0c9e382973054d9d968a1f0f65052e452f23ff90cb805320537157191f3c051427659054d0b02e88e14bc85c2431b34f390c040c07028a14aa515f60b0607eb222dc73fc13b20a5c8a5e42e123ff90fa407f902e28172029ee55aa425b015044f6807ec42c0d155852f3569820f406619acb06d8436ca361c0d8a0d8607170956051c63db72903052e452f35611142e0535050f83d9cab1e87d203fc83d7913de06612ac4cd6587b701ec814bc86612ac48a4ba609c29790a82107a436c2fd94f5e410050a5c8a5e45c323ff9aa64854802a4815280f8807da07dd81f80103c041202e802e9852ac0f4f6aa3210d409ec04b629e7155a00a280a5e4330cc13852f22a1814ee0a7f04b7841e91b5c8daf436001b080dfc07210366037580e380ffe461702ffc0c6aa86e5367218900c520afb05830be310fac88bb1d1c11810a91807bc42688317d947c14b91ffcd53a483d236b909ec06c0037f0a4d515ac8afb02fb407f8297229791ffcb9d6427b016040cc2051497f9052e452f217090c6cd4f5430f030f80c4007d203fc817140b900f5e44f79547ca9b2550a432e029bea05c14b914bc8ffe421a895611b0c84f6025b0361c0db00e4e083d0401c4f684d6543f6214440b0207ba43e035409d41c14b914bc8ffe6a6c8ed3d0bec04f6028a54f782972337919be8cc6033201a001a3c0cff034694f6514be71d29acaa157515d052e452f217090c6c8ffe69fe95158a99a8601030103fbc0f5a89ef027b012d8a9a254d916bf83f590b020c3743582359d198c06690331033bc0ce4e85e14bc8a7f083d21b611b0e0d8607170a38d456c29790cb805140f5e4f888246231b9a8c285a902d501268190c0f575947152f2a6145d49471c29790cc20bff028a02dfd2274a2ba0802852e452f22e191ffc8c2e025902a1814ee0a7f13ea22bec160c04f603f4ae8e08c083a23203fa17d8515cbae34d448361c0c522af903668375c1c7406354312152301ef684d10318826f90c2806e14372213c90d800d8e045da1c540e02043202eca2f1c56b4245da8ec22b01d41b35b019bc8cdf4338a33180cc80ccf034001a281a3c06bc034a0b105a7a68476023a04f00a7ac249e0a5c919d443b010d80cc48cc74332a333927c80cc6033201998199e0d2606bb940881a3e06b9068b8b10509f2a33e14bc918d2a2d22a1814fe05410f5e107a852f263940a28292f9acb0435052f3513513ce0542053f0ca389b6a89ef0f5b044412ac222381afe86c146c321b190d8006c206c3836380d9206ce06e781bd81c1e0712038c838ec0e4206cc06eb01c700db006e60727038bc51c6540a458302b3c231a048c452f231b9a8268a86053b829ec14fe04b904b7841e916f40456045d82d580c800c8607aba848509c4863569428273d098c047002c6062882462297918dcd40d42d4816a9ca6c2979200e05149acb0a5e69ff9500c23d291384803814515414123118dc85a902d53f78852f22a1941e4123114bc8c6e428d028d8146e092e024c8321c0f4c89ef26f5814b91ffc84f629f583e3d160d4f5e14bc8ade05ff819840a281a890d022abe41b0e063546cb01ba41c6c5285079b2273909ca84c508ad0a074f680a069ff28f8f82972297c1474505a0a5c8a5f1422b0de8200b4ee45c3414b90cb80532029a029b80a70124e5ba1035bd0d728d764663019980cd2066e033a034181a5e066506ab033da9db437181bfe0e2e51e70b86463734e0d0ba805d5030201814181c53aa49980504c62e01ee614bc8514092914e6d0bec12b5299d03f394eba8ef75136a223ca70807ae44f7d38b852f301fc89dc0fce53aea2ffc5ec4d39169c2027bc3d743bdd4eba888f17b134e100f5c87a25c5ea361c0d9a06d803748375dc6f422de4b0c2e1918dcd36345d701888188e0a5e69b283be9097405150aa621c850d800d7f037714da9266014131420060d551e80f5f42640a1dc3e0c51f424a439f35cec215869944494a99d44cc1fc4d4d14a6c0925280ff535142b094d6829ee4c784a0e292f852f23ff914fe0541025d01dd80b04141c296fd180852f226b80a28534a42a0812e8a66241ea14bccc78427c14cad15f74ca21ffc8618099804ad414bc85142997131e19f1084ba2998a1001122eba2308ce8118508c0bb0c4250041a92c143bb90eec4d933d790a5e427c14ca80f394aa6a650ba23757f4f2a13b4141d8200a2979170c8fff025f025f80e64075203c303c780f208f270797026b8a62085f6033081450420228f904dd2ec0e7c442979a5e25303450b94b7115f652f403309305d89dc2f8c55e2ab0dd87cc29790cc20514296d22beca5e84c1744f783bfd89dc110215e2abe31245c49e392dd0a5e425d101fc76fc14b91ffc859c297301698169e0789476fa12d810fe05828655052e453701698169e0789476fa21fd532c506009b4a8f48e130a5e4330814b91ffc84f60297229791ffc89ae295981e2517fe52c3078b21604a588854104f784f691dfe8435044783b7d096d1f9e760b304e0a5c8a5e47ff22b7875e88d8706e3026e909bc854104f7810d44cf68eff425b02bfe3f3c29791ffc8582096103bfd13de4c134259012e8a3403b7e0802848c452f3491d0892044d022702278113e072d0398839d81cf6074902060207c092c0498293ba29ec0a8204ba072f24948a51e44ee1cff05612867b42904be48d87037481c101c6c527f2868a2e1918dc8ffe4617019380bc418367ec43a1a0e428e47436001b140e2a0dc70380403987ff30e601cfe941009fa02ffc15fe052e68a8b494d096c50a305c3231b93962856c456ba361c0aac0dd703868389c1c9c113842e0232780b1005b50324216d10cb205b91387aeacc0be827220e6b0c6e472f29d2d111e0ade048b272c50ad88d87058b01c3432ba44e2a3584c7869218c3f690fc1001122e8a5e44078102008940896022603a3c523e09ef039a3489c0e5cd22b073f24fd04ab00bff056ba49480aac1fb948eca27087ff216087beabde565ad0ffe66b40ba3c1cfcb2ae02c1148610beccb5aa3ac51f728ff9483c14bc941d66b429c889e7948491b0e0e27072704d7489c41b500dbc0e2e5ca305c247ff215840b04520945cb5171852f21709a40685c603baaccd281a44b0814bc89ef28b90771852f23ff90e9c89ef26b40ba3c1d7c85826bef0400448ba14b91ffc8481025b1471d0ac20582043f94795081208c6046381da08746c6b35f89b2be852f2b9ec080085c268d0215140a8c0a8e0547810100b8c05c912aca9315395c417a08008a5e42e1212f012f40e9f03c89151526d8255805ff827bc4bba9252261e0efe820021709a36c854502a302a38151e075c03ee010100b8c05c907d3a4db04ab0278b092925598a0ea4db027e8255805ff872c51b0e125207138789dd5ec297909640541025d041e9507886da46c3836381c5c0e460394519c87ff2160889d6087f764f107666bd2871420bc41c6021a936c80c6886290e47146400e85461a122e86364517814600f8a8ee743e523dd98912448598f3454528bf83bd80eea0eee4a0d91d043b8d12141f8c840042e123ff98912058228baa15140a8c92fa89483b3e43f844eb9747b5f7852f21d241dec84ba26b2aba3c13ded7a60a5c8a5e42e123ff9a2a8874c076b81db40b8a05c807e7b41b09ad0077c427b012d80a284db21c1f29e2c0fd8ba389f73052e47ff213d80802848c687121188119c08cf0234024d80ed4040d075fb45090a5cd0d042885074852f2145017fe2ac4431aa361c0e4287224723a1c911c4e06c0036101b141b1c0d7f037701c541b76070806e381c000dac512927a44f1e829722979170c84b6287fa15041d5c8a1f2880ae8e07446404464f181d55514c07586889a10d40ad889bf5bc6017944c7c245d0a5c863663020ea0d456050f06811219c5198c0ccf281301a5020360539431f228e816de249e0ec2a58b1d8d05c042da8fd490a5cba381d1190111a1ce843507572287c93c60755545301d610a5cc6041d41b40890ce28cc6066794098a05917f6170c856c456bafd50a14ea1d614bcd0da439683af9a0d8051426d90789dc1f410050918d08943a481030103e0496024c1433c73fc2738733d359939dc29790a280bff1562218d51b0e072143912391d0e488dd703880389c1c9c06c0036101b141b1c071506cf0371c0e0006d62858039790974088f048b244e10ad8858908e50a5e45c321204a14285412852015b115ae89be44dfa17d00bca17660a5ccecb450f8e6e889c217010b6a052e452f231b9096c508a03a0afd8016ee9bdb1387a32bc24cc0738428713b2c80728ad744f78155875661cd615bd3c5614bcd07543f3335a0a0d80ef6622c8145017fe4db226b2aab1127e80ad744f78361c0aac07ad47138a88dd59d41ca839d409c2975414c52f429799ad0506c2834853dc5391359614bc8a7f1562a83c8297212d8135c407f452f217d80a282ac466b2a4fd01b0e0e27282da10d5d5ed36d5d5ec297914fc0a7fa0630a5e4773a12e88d2a1f220a2810760a0ecf88852f23bb90a2a04ba0a0ec75ea79537f282002245d08c408c6046381cb40ed043a35f9e46b3852f340f108c4072d028a5038a81b053dca070874980ff30c7619246b383b53c348396c1af84f7b5f783a4c4ee987f4d65852f239d81d6c07d0028a4c78851d148f852f21584160c05149fd104b69051052e452f8291c0a4902e2122e852e431b2337819ee0d2606bb8ea0d233a8665433301ae4a0188a5f05238149058828927431f23258114c08d6128d09174297218d91ffc901b029ca18f9147406110f91892782e1218d99fdc8602060301da0171e0c76077b311640f708f7e443f124bd75068474023b023b819bc8cc69ae30400448bb3599118c08c72545874e95622361c0db00dd7278a93f7d1d6c07d0187ecf8888c6829799fb2872c074b080227c453f5508c40ed70f13cf888200229790b84cfc6425e025e80ea2079103ca01e2920f44c4a661e03bf913dc3bee0a5c85c267c3a12d89f6e85cc03b6817140b9007ec483d0e8e09aca8a5e427c43238200217099f54854502a302a38151e0ebb03ee010100b8c05c9083d2559852f33e990ed42e7b9f114fa203b093e2175ca297a74464d662022217d80c6a872143912391d0d8006c2036281c540e100dc70200a123193c6292f27c42119808d00ea743aaade31159e058e1d8d107a98f14f714ed104004297229790b84854502a302a38151e07dc0202017180b9224944298848b9994a0f4e44f70f37852f3359992a64e8a14bc85c2431b226b817fe06354390a391d0e4886c00362836381afe071506e381b589e904f1e083d100ec9aca84f827ac217300c793d1a0f4204004297217099e8c854502a302a38151e040402e30172449288f4e4298932949174223c1d3c95620a5c8a5e678f041e880764d65427c13ced0a62122e66528f2f87a3014b99e5a8a6e029803cbd1ffc88b706130ea9d94d82ca742763187c27053ca8769eb7f20ee1052e4299014d0249cb742035ca35d90ccc06690332833d89e3289b60802848c42330233809123a7a14bc89ef027c125b8797c10050918852e452f23ff9104c0449044f01cb40e620e76073d81d240e980741427b1359817fe06354390a391d0d8006c5038a8371c9daa0e5e4447812e89dce4ee9039aa22dc184c460f24b713bb55ec4a2b0092737f2a4b70bd894560124e71090a5e44f7cecc8297214d814dc0530276f01cd59cea073842860e6e852f23ff9116e0c260733b29b009da84f8026409bea7699278c39ac14b914bc89ef273a81ce10a1c4ecb1bc60e67821a810050918852e452f217091ffe4e0a422681138113c089f049d01cc41cf60e8e42060207c092c04980330939e515f60b060567815a00e82af6266b30223c1cbc84b623020e88c93c64da911580ea0d0e6a8cdf4338a399d0cc80ccf035e01a509d1c2ac4431aa361c0e44ce89436102edc1b3c3e6142f303a199cd68470058fc6b0831213a251b0e0e2e273d1858852f21ba41bae0def03880389c1c6c28a8039c2b1050a3839a04272229dc136e277a9c303a1a507e848105ff939d07434a3e052f43ff99cbc8b1f0fa42361c0e083f6203a0a15f80a5c8fff025b0ee307506c604059d833799ad8090f4663024390cc4842a18dcce48438aa1c591c5c86c003610361c0dfc07120390837e81c9c0634431aa9710189c05be4324216200c5c05600ad34e0f1fb101d0514bc8b86463723ff99acc058124f188c600e6a89ef0733b38b5189c0c4f270c0176530b089a606c38375c1c9c04f044ef21968324429795588863546c381c850e4486e906eb838d81c9c06c00361038381b3c07080587011c00b1a99a15097029ec2e042e193eaa8c4f0393217650d8409a602f883758278438190e0886c006c381c966e04297918dc8fff270021984197e065e03e6019217eca393a0918852e46373361d9b4ccda826e0a28d8146e0f87024c8321c9bc68afb058303e3d9acc49e3025b01e999b522558422201b050d8406cc06eb01c7011768486135c0bff12ac235fd0d8286c64c3021b000d840d8e037f01c480e420dd60717818d50f928a5e45c323ff9189e05d942f882f9c17cc26ce454f016201f1e85c142c08150493c609df0f4d09ae9b6b18584faaaac4883d2a0f10db48d8706c7038b830b0aac4439424a08297212d89b623f669b110afb05831364c9acac63b26d491f9c3d261ea67446ea9e0f0821b54ab1463d052f217099b3c8f8702e301dd50974fd627edc4d93258c3362115f6052e53b4336510a7022b0249d4d91754f107a5fb286d88297212c80a62122e658c2223c14bc89ef2652877189b6255887ff81f326c24223c3bd43ffc17fe255866520fdf8297212d9fbf4361924a132f62ea41c861c5d338e0db49ebc46c701ca12c4c3ffc80ea1f961b0e0e4e4b13283c39a50fff0697034f81a9e0aba2c4306744663478d852f229fddcdc29790a2aee6a963c3ffa0a5c85c2431b23ff998f085cc02e681878187c0c3f0310018f01d2c0ed702e2817200c744c9a07e7b3301096c0aff26a581fb1160c258052db0ffe456f134d017fe4aa823020e7f81ebc88b70613118290a5c8ffe466f219c10ce48cc60333019a40d080d5e06b382fda65fc14b90a20087e267083d798c083b8c1d41a337919be86704338a33180cc8066606678198819f60d1e034881a340cec0694268d8c8e9863c17d899fc852e452f814c8122e8fff26848293d091a04aa0897272210f748b3b44fda235c135e497e08008917429723ffc64c00a47040b2249d08d430de52b1090f83f9333e50a3807ba6498432782002245d1ffe4cec03e02281d64c00474047702059124e8b3b0235090f852f214a08cb00a87437b237bd0d800d8703928ab11391c61628fda8cde466fa19c9198c06640334819880d080d0f033e0359c1ffc88b70613010010a5c8ffe5c1221380114c04ec58722297c0a6404c9030e230dd102c89af023506b890ae4251a92a81df20c38853221890b864637235fd0d8c98604360036380c620c5f0390838bc994c176618dc9cb64e7fa35fd1b0c986043600361c18be0721072706690324526107ff435fd1b0c86c64c3021b001b0e0d8e0390839381c5e7d761ffc856102c1132500ef8c6950fe5052e425b021fc990689ae23a0910001ebcc7ed466f219c1198c06660331033bc0cec43270f750ffe5d93b0c900fea8aae059d0ec70618e8f5e42fd4741847728c08200214b90b848ffe66251305d0a88054502a302a38151e073c03ae03c3c0f8407dc0202017180b9204f6262bb18f00a5c8fa74f740ccd098b284b6043f895250bec93d60eeacb276be3052e47ff230b80faa8581124a2ccd0096c1a0443baa361c92a80706710b04004297217091ffc8976025e025e81cbe0e9f078383c380f224545427b4c23848ba18d91ffc88b706130c3911a1e86884344a33180cc80669066f01ac00cf006b80351048b8249c08bf461ba22980c1405711027092785ff8aa2592a80afb058303b790f14caa8077f222dc5e40a88a8c73052e47ff213da609c3c9a35fc1005170c8ffe635292d610a90054902a5017601cf40eba07dd82078082405d005d312ff115f62a8646c3837fc15fc26ce0fa94bef203f81dd989dc07d465f8ac6345ec4afbc021a916bc7a7c1f59160c9d2e0bec4be915432361c1bfe056996b3052e65ad01f5989d6456a03ea32d75090204b61d119181074704b7707d7b2e69194c4bbe421a8467515ac86624332a1bf91bfe87004380a33180ccc06c006c381b141b1c06b006bb81ae41b7c0e470372018d1137c879c462f9228c26b414b90b84863647ff2ea0d45600cde466fa19c50ce4863e43ce233180cc80ccf0334818280d0806bc034a0359c186e84e01c3982f381e9ebe616451a2edc1b0e0e46031a2317c0f78c4851fad0f6782462297918dc8ffe4617113fc3db606484392a1c991c9c86c003610361c0dfc072106eb037780e380720037682b590c688614021a83199750689f624e503d3d09a20528145332c75095a13ca18dc8fff058f913c81f5ec4ff0f6d819210e4a86c0037f01c8415ac8634421a818c87506bb8c07b3b121419bc8670459d833180ccc0662515f0776444791625c11c2c1889dc1f520802848c45c323ff9185c4b18425f025f812fe073003a803c98081c05d1259322bec0f18cb3042fb026e90dc286e246e32d1990d8006c206c3816b816bc0b5f06d701b280dd006f1038d024f90c1a19184290a1158273513b85f18abc5421a8b0dc7f120edf57de117a877fc13a22fd4aa191b0e06c806e312c6d09023b0a45ffa8fa82c0c56a852f214a0936c3b7d8b86888f2533474f092901001122ec830657ea1128112c089707478cb590bec4b090fdc92550397433790ce48cc60334835bc1ace124e1544a2c180e80caa81c39873482002245d0a5c8ffe654122318118e07682541a12d895162a8945ff82c180ec0caa803aa222dc184c3504029723a992cfc048c4297229791ffc8c2e2555b2ab18c3e04350d4487af034021a0446c3836580dcc06e9037a81c340e200e27071b038e81c9c0e5704e312aed0a38053a051f028fc9560949c449f293f5148c0b7602da23abd8e1e0c5f04df2a11865bc2979150e848c452f231b984e08c7e2135a14a4127cabc931c7052e429ca3499198c452222cec37a618eb169421ab1968200a123118dcc8e10d448681155f20d871437218d51c9c465c243a2ca0d3eb68c5e024a01c550c909e7c4360066900b2c06e1037d01bf815ac89bf4212055582972144010fc30de433a233180d5213308a0349540e9d052e6501a14d814dc053005331281d15bc4a77450f01ee22b543ff994104a5b652e03098116e4a6c0276213818c3e2fbc6511040047ff2343d0d128cc60334819b019bc06b0035111fb5117e8c37420c015c48c40110a904014ba91fa852e42870287c7470404442fb118100b84863647ff2aa259472843508ceaebcd0cc48cc74332a33180cc80666035801af80d72486d2509a307c0c2205ce431f217680c9212810f61091742e1218d91ffcba8351580337919be86724663019900cd20d7b035e0359c90da4a1346178307c0c2205ce431f22edc0c92064d42d6016b4124e84a80c8621e9118dcc8e11d79b21d134088caf06c3b52382e1218d91ffc8c3745db018280b9c863e45e7819590b6c1eda889f25564ee6c44f0297320813b9c14b99280c98c64d4126ec93c604b6203fa17091ffcc7e748cea1989198e86654334233180cc80666033483098116e06b0069f834dc0d720d5702b68493815ee8c3742f441478297217090c6c8ffe425b0e88c7470404464e511fb5233a86624663a1995198c0664033301ac00d100686035c84f1409c010b123f8be6182e123ff919bc86724663019a40d080d67027004f1421623e61461ba17a40c14523a122e852e42e1218d90c02060206039116455128b0607eb222dc8c0839fe02762b81c0a64092744533f4a8297217090c6cc99543010301c88b2087e249283f598fda8cde4339233180cd20d0f06b384c850a64b4e6265a26841331a14b90a700a67025a11d613e844cc20a5c8ffe53aeb254c92aa49824298848b9184c08b78c1905c247ff325b85ec4c7ed466f219c9198c0669034201aa41ade0d67092704f14216205ce461ba17a40c1452b21ffc8c26045b8bef192c2461f1c1ea138019bc86724663019a41acee1ce0a5c8532029a049396e8406b8435d21990199e0688068701381be743bd9111e99360a5c85c2431b315a90c040c0702e2022dc642613214299013b1239e868846630199019bc0cc7033c30dda48ba1eb555128bff05831238434089a8906c38abe41c9c286e431ab197090e8bb860f43414209fd3a8363021191419bc86704663019980cc40d1e033b48e28583072b8550c9c9206c38ab1130b087f045c32313c0b5c0a9e02eca2f99a49414b9920084b613aea48b915bc44f642fb124300ee2888f91c9490a4447c5fa83b83238434089a892476a361c55f23b864727122b5437523304eba8ade24779239191dac54305ff8681135120d87157c8393850dc8635632e0ee183b852384111e1dc691c8c8e3506702ffc3408aaf91db80361c1c9c817e4c9a1dc617ff21d28046241e09188a5e46372956177320d7f4360a3619419c1860436001b081b0e3283437b01c481c3e0e4e024a06db431c645269164843508ceab6080cc48cc74332a33180cc80666035801af80cf206b909270ed3d0bec48b96436a5e78d44868111b0e0e4e2459aedc243ed21d03d5501fd0bec484b456f0e88e4565197031acea0d8c0822b0066f219c9198c066906bd8359e4434123114bc85c2431b23ff90db006e606eb837bc0e200e27071d039381cac2a866320882a8127c8c37556c02958179c061105bfa2a1d7cc2863e42d6014709f2caa2590da48785067095603408bb7006c3839388e1e205f4a94a391d0d8ae9720f54c87452ac289203cf4681134021a8906c381c401c4e0e4e8eaf0917452f218d918dc8ffe5dcc8ee543408baf346c3818a40c640c5e06cb01b980dd206f5071b039380c908649031f21844186e990e06078249d4bd8093f194183cbd138c149c451fc26b8200214b990788532029a049396e8406b946bb211810ccc0669045b011640ccabdde55128b061d5fa1ea54c7025581573aeb3475e68d87031aa393a33dc14b91cfc0ebe03f311d79096c48234288021f84d082663134804939d68c14b9903a8a6e02870287c8337060e0b848ffe63f8068113d781a8906c381b340dcc0dd703830389c1c9c2a8663ac8f4411f8e85f61ac501f898feac7e74613022dc233a86624663a1995198c0664033301ac01a7e0d37035c815b4249c0af7461ba2ade3ea41ea155f2063555690fc682f4c710821a91f4c8fce1ea208c28460483681148114c045821cf05c247ff2a541184c08b70230233790ce48cc6033481a101a1e0d6f06b3813805e40924e02f4830dd176cf9860918c787456f11f1986483eec0e57017050b80905e02d8816e8772a24fa1f8ebd104200210050b8485f607e3283380b5c25b35a3301ed10bcc09a61f30a26e90bb80bb7041f820bd084c47a2466f2337d0ce08cc60332019980cc4068a0346819d8102c88d704ff2fd38483c100108c28460445b0bdd9198c066e033a01a308f203b0c4453a19e5106c066604ff2241d1a2cfd3a122e84a1046b3754833b219980ce00460445b011657bb41f8974462f6242fb03f190a5cc6e707e3a8ac07506bb8c23020d47d19bc8cdf4338219c51b0e0cc6033201998199e0e460331033ec0d780676034a018d10c6a862406270313c0f689281108923de911dc2c41586f2297e0a143bb980cc0fc65a7e08c51a9b50c91424cca120324123114bcb283557c812500c689b6d228a8a8782b08510c8e8007f003a101d888e88c7451e5b213a231f4d52c95ac26b88e8234e628ab04e889cd052e42e1218d98d2a46ed238921808180e0e8f03b403bd98e2685f60d0231afd882a0d8703dc23938143e470f04df2132010fe471e0990a1ac10d648cc603330198819de067608d221128297214c80a7009d64687a1a21198c0664033a0331c0cf0844a882ac31e8de247088d73145b3e5306e146e3a1b000d8a07150723a05fa35309b68d022361c550cc324043f91acc618e92b54354a3559198c0666033a019e40d7246f6092704691d6741001122e88c6046390e80e87c1001122e88961efd32d6821a91b9c8dcc8e8f196b2f794891c2c7e1cdc14b90b84863647ff31add0bf40bee02fc11ae58d6646be430081808180e076803fa311648d7ebb330990a14c814dc296a46630198819de068006878488c269490ad44eb219c12596899f4333011a811dc06763a1f463e0f5b0400448bad399118c08c787470ef603a743969863b1acc1dec074e87290b3a03fa03b1e27742e190e428722436001b081c1c0715038402c388c84176664f0f4be122e86364517814640e72075903c283e180f9a467f03e2a3ff90b04468103e431a510903139e0a5c8ee7425b11a088d168b3a03e530e697e8c1f2a618e92b54354a355d198c0669066f019d00cd0abce556014ba10fe41b11dcf464316c10c3148cf23e3a8cb83b8641f5467713268ee78246214b914bc8c6e425b0e7f85a768bff1b092680435122af914372361c0c6a87100713839388cb83283424a06db4150e865803242638d770c1e6a18dca05f462708ab5db8429790e2a8716471721b000d840d87037b01c480e420dd6038e01b600dcc0a87431aa18d186020c4f25030d065dc50d0790ac25588627858e82462125041d8d48e135d13a2111e3b7a160caa260b8485c64c3b0917431b23ff961c88c26045b8343d0d1086894663019900cd20cde0358019e00d7006a20fdca30dd114c057103050249d409aff26181e273a08522bde0c6c8ffe434221a150d0c8d0e4663019900ccc0ccf035801a201aac06ba061bb0534b10414b90a62122e433c2d40033d4ea0d74e0919d427025398332c2b7a00d433bd0cf28cc60333033780cca119d75070917467784950f8a417098be28b9605cb83c981f760ffb22a1914583f342e198bd48bae05d783a5c0ed807958a27040145c331705105c0976039801d401e1e040e020881744174e45c3582c24a65160c06e143712371d0dc886c0036101b141b1c06fc06fb01b541c8e0701048b2122917fe286e431ab17100aaa0ad64597856082c5346687ff316c03c4c10050a5c8b8647ff3157d0a88054802a4839e81d740f0e040f01740174c04f622d781f510b0513ba09188ffe42b08c09c73ac858122c482ffc15ac86fe46ff237fd0e008701436001b081b0e06c506c701b401b7606d5072381b90122c848a431aa26f9137e84d11e912263d163e18f7507d21250189c058a49fb05f6056b21bf91bfc8dff438021c050d8006c206c381b141b1c0e3f06dd837bc0daa0e47037202459091489be44dfa134414bca86e44c7ae738150e8a57052b0ffecf3e50115266086a946ab2355d198c06660334833780cf2066861c7454322a286f248a96455722ab22c7c7e8c720615f672060802c5160f4706a2440e04512448b2122908f2082f446f0fc6829723ff93dd004f620330d4ec7d7410010815145e0918bb9a4f549148c8a7a84943733048c6290a73bd8a5a09164245314ad08f2093e436c21b691b0e0d8e07170ab110e507d561b4cc0466a930401446f020bd1afea24803600369838ae122a35f01c926b1d328346c3836180da80e2e18c4a245909149c921dca9891a190078884d74482852b86f6cf3e43efdcf9c10050918893e628521b610822041206c3b6128246224f91b5c8daf436001b081b4c06d1024027c5833a27dc1fb5c383d0e108709436001b081b0e0725039109711247c33d96208866906bb124e862f083410c689e6c0e15052e47ff213d9b08414b91ffc84f66a1f14f789cd0b466b11052e452f23ff91ffe4482425902a1814ee0a7b226003fd80ff807460767013d80b04350f226781de980e88d8706c3051f5b0943ffc10fe434542ce02ce81fcec4c1226281ef987230cb609a20632196ba17da1e3d0cf4297429790974107a44b7836b91b5e86d8436d287140d8006c206c3836380e420dde0376838b86c248728082f010d484f444a4895105a0772b052e47ff213d80b0512720800891744630231c0ed00ed703a730c9a1d1d12310b3805a005bd81de10a5c87421d9f2a2186a1e8f7e43fa223b80a1c090e49aa295ea24481d080fe1122276041de20ef0c4851d89c32a829721438143e1ec2080089174297229791ffcc3844330911b1112c0e8f074b013d80b0432d6495aa1aa5198c0cde1efa81cb9512835880e85052e42e1218d91ffcc40f42e5018040c040c0603b4017100c7204f602c1110545cd485f6222a90f0077b414b90a70122e494193218297221fc096c444f14441113a214ca2e4297414b914bca96a46630198819de0d3e158684c850a68443a07bf213440a5042b661e3a317c0c6207f061ea0c6e848ba23b839108675433b219900ccc0cff034681ad40ce006250230aecb00f7085004dd411c583fa2fbb0772a3ee102e0217055092bb3e42da816b07770bb5502bd215f17684093f02b1022d821ce845224a7059c220822ce80fe0c3fd0fe93bb91ded052e42e1218d91ffcc3bf461f030fc0c400ed702e4013d80b0443fb42ce1069d167407f243faa83fd7dc30e660a5cc3c1443f812d8519c288614b52c31d198c05f6067781a001a3c0d4721ee81f0176548a470837a24fc87c207f55f760ee547dc23bb8509308ee02c925f6d0ab4267a14bc8c6e4268814a0856cc3c7462f818c40fe4a1c512fd818d50e428e4643600361c0dca06ea071b81c941c4e43010c9106344390a1b000dd806ee04fb287783be22d3db0c41001122e852e47ff30e61118c08c702320101809ec058221d010e8c0e9ca8931863a17d8256ac29f21cb81aa90c688eaf4332018a40d020d1f09e017db824085a0925fb06ae0b3841af459d01d891d8ebf46107fa361d543446361cb50b9452f43ff90b04d84265ae92b5456334e58354a35591aae8cc60333019a40cdc0cde033a019e40cd03df561ac84618297229791ffc8fff07fb01ff00e8c0ece027b016086b8e4356429e0962580ea8e4e495aa361c0d528d5646aba36186c248cc60333019a4086a147d0337033780ce80679033401de97bea922e21a2a118516740fe761ac01ef90a1c13e1761904d103191497829723ffc86888d8706c3038b86c24905e021a851f40ef484b621a2a167016740fdf4fa40fe7a19f052e8297239388670433c443f812d886548a6e759d0fff03bd2d3a031c90cb21ffe059c1cfa81de98658947d46bfa1b190d800d8e20340fdf895ab2d787ff8de143bd4a5a925f901d61edec3250a5d059c76050a1f42250b1f7e8d05c243d083d182e7410010a5c8a5e42e123ff91ffe097604bb812f012f4097b072f81cc41d3e075103c203c380f1c0f1f43c881e480f280795040702e380cc2420d42fb0145009ec147a85f9048c452f231b90a4006516911052e47ff2160885c884b20298814d8096c122e476f219e1169e066403440347c85d630e41dfd0a5e614f818d10c520a0603c1214a2153d09d41dfcc1bc216610a81086a087f076f22d3c853e2070031aa18d1351209164245218900c52046903c022398847409fe60e08782829722979857a42c4076f214380f048528856d052e452f22d3c3eae8d87203a214a20e0414b914bc853a215c30a9e0e0414b944063b7a08028a5e4543a88090dec8def43600361c1afe06ec03770d84913ec083f145128a685a790a7c519806344a3e8317c3e1e7a3a853708120e4286c006bf851f557cc3bed14bca88e2148228f8147e429346c3c27b927ea3c5d0b5cd47e09188a5e463723ff9185c427b46c381b601bde0706072703958550c8a87452b829580c90893e42d907c0422c42c1e4b0a3c5e080284d104fb0142110be49b609d0424f428e106f084c84ac6091898c14c8c024f90b62666609188c6e463f014b50928192f42d83e7f8246210d410fe0ede45a787d5d40e01ebc0d448a1a51b0e09164245308e8095c06f50473024f97954846d0d2f1a15829723bed846e84352103821fc1dbc8b4f0faba81c035120d87048b2122984360469047301e018474078242861ba68200a7a3911ee51ba842241bc048ba14b9842442206110a29180a4a092743c02235813f4868c4346a33180cc80ce7033a8c379121e8b3a08f1374220f90ede45a787d5d1b0e420f4297229790a440a46203a21e09147c1e8e5466147d95578cef8297214c03c1eaaaf1a1f052e47ff2463484048cba065da1bc852f212e810fe3b7a1dbc8b4f83850a5e60df014502886288e83f9050e0f0541c34297212d810fe147a20fa8880e0f3c3ff9185c0b3a078ba1e35438a20ff5f760361c0e0c0e4e072b0aa19838e2c1e0a5c863647ff2a2140f14ac0220e8107380f1a924905570159924228d2f434c2579d198c0666030881a441a4e25794527a99ba0e281e357dd80f1750eaa87141b0e0e4e072b0820877dc38b9f7342ab811dc491e1dbcb5881e2f1a2e2fb7078242860780852f229fc20f48dae436c21b690d800d8706c701c841c5c0728102f8f1794480d6203e44fcf43b14297909740b4e16ff0400448ba2318118eaa520fe4b5880ef9119d443b010d80cc490e74663011680cdc0cde04539fb9852f231b91ffe418d4330832fc0cbc0ecf03c801f301fdc07be43f2afd4432443ffc1ede8eae03c083db80f6407b043da21698519895621ffe0f6f60bf87b49fd00fd7875701ee41ece0781052f305640cc205a60f5e0123118dc9a044d008361c4230071007138393875f4baf360b4216a40b542dfe0f308a5e60b1214e829388c5f0f61048c452f231b950d28658032421ec10c6405294ac70a5e4543016983d7807b207b7107a875b81e180f880f8f45830169a009c17091ffc86120806230dd0bd20bb60b9d12250dc30ffe457f904de07dc1001122e8fff046b0235c420e0b3b4493a205916dc045c09590917429723ffc823a8cc6067f01a301a4c2aae48cea21d80cca8cce43330333c0cf206b9068b849380a72852505230249d295e0f6f446b2126848ba14b90c6c8ffe47ff8198819de068a0354835bc8100924e066fa19c50ce4b74243320333c0cd205250523014980d1a069406b38249d295e063e47b7a52f511ac1e650325042c461bc12310a5c8a5e47ff81eb16c248d87036c036e81bae07a0451f05271711a093e47b7a329855f204a8206d214c8249cb74206b7a1ae5198c0666033a01994233a3ba16060a167169c417090c6c8ffe60472140481708cc6066f01a300d6040c148cea21d8086c06654873a199811ac06b91baa018f97cc2af3645e70192861bc31b952d4846042ce022b850dc8c5e0657032be03f4245d0b84863647ff2198819de069a069f01aa41ade119d0493a18f911ac409b2050030dd179c05ce5baa21a350cc80cdf033a959d86b3af7310cd2047603392f7682e123ff9185e0bb603050f985782c856d02f4023b83068090748b32f76829723ffc0f7cbba5169c246740b38296a545a833180a728691149f0b471fbf134b0a73119d6ce32c375f1904f14279212c5138e04d204dfa23fd0dc286c00da13bb11ffd0a5e436c037bc1c9c37905157048c50220d849127c8d87022a81ba44e7c1c841c5e817a3eaebb4e77a1110208d2014b90c6c8ffe54710fe2c1874861c48298184080a89057064b8c9a8236a14e60c6c863e571f1b1182462297918dc8a87452b0295c127c864845b31f4987ff900cc3f545d48e49501007ff414b91ffc8581025b3a3a82c0b18b85c3272484b121c9730c10a5e44f7a8aa85c32a38c0ad88ad744df22a7d4724297980542589028a0ca9814bc8fff05ff898bdfe2c1c951c9c86c006c381bf81b0c0e2e50cf0400448ba235c11ac08164493a265827d484fc09b340141fd7a1ce80eb40f8708c6c01383c23faf9ff28febd09188a5e4637212780a340a36049701264190e0774425d019840a2a32a612f92ca641b0e048a448b2389c0b8285ae7ff50b2e18cd040145ff899507f7686fe46ff21c010e0286c0036101b141b1c0dbe06cf0391c0dc8286e42392dd21108c0a0f09bd0a5e5fd7a3e780cc2052e452f22ffc0a2832a612f92361c1c4e3fc542a0827bc0b80baf642da812d87f8e919d4663a19950cc80666069f834dc0ada0ffe457f904f87ff22bfd38a4fea10dfc87004380a1b000d8a0d8e038a8391c0dc866ae0802a86742b622b5d0e2a871642a801b000d84082f43890387d95c4feb114bc85414fbd3faa13c4a7cc852f215093ef410057eda856c456ba1b000aa006e113c5082f85c3231b91ffe0600030201818191c0c8f03a401da40f2407ce07dd01ff81fee918d14028fde81deebf851fc3bf7c86932a360693c3ff915fed9b20a5c865c7eb905f603f8a2a782996856c4703a1b086ff43ff915feeb460fe285ae66e3155d1a6e07f1852f22df9150c16fa0e2486c006bfa5589fb48fd8d3e64fd702974223c3a74223c3ba435fc0e2a95b60ce8b5750ced0a5e52c0a2a1850788d8706c3255882a0a7d082d702a782bc431b91c4e0e4e193d1138825b04949880c28ed620cc41c52f43ff9086a252e0a16a61d852f213e0753ca18c3b0c39391b0efd327e9a3ffa11dc52be15fecb5a1b0c255861e10ffe445b83098641030de080089175f70a102408c4049103ad01da07e783afa6b101d3a7dd83f2b438aa1c591c5c86c003610361c0df40e0f039081ca41bf40e16036c0393879ca1d8a0a5c8a5e482f0ee547e2a89e704f781d517e248d8707270ed3477a0074e425b021fc0ec4b51f42d702b7816fe85b54e293f1147272361c41fe1d8a0918852e45c3231b91ffcbb4d1010afb9577a007224723a2b780e9c86c20362836ec0e10072a06e3813d8096c087f03b1282080b5c3d3205bfa16d40b7405b912e029c50127c8648460b815d87c521d520e248e2743600361c0e2a07250723202187ff230b8404292851c8d040142462f0c51b0e06cd036c01b981bae0def038301c401c4e0e3a0727039581cae3d1d4390a1c891c8e8724436001b080d8a0d8e06bf81b400df80e0e038501c540e300dbb03840371c0dac3dd642fb0faa508cc08ce039603ad81d76076a03b683afd091012b5474f2355d0cd2066808d0014b9788e3ffa7d4c8516039d3dd3848ba29790c6cbbd01f46a28bc0a3207c203e681f400f8a92b54355219900d10219d029723ff909ec3e8e569daeb3d7cf0a0820f35351f0f91052e47ff2f7cc7c023e4a07d381f981ddc84f6029723ff9185c04b61f3f0b0783281bcd856f0f9740f50bacf5f3c2820879d4100509188a5e4637216187c06064842d802dfd0b74093e4a3a02a1d0a503b971f322269834c009ba441f882f85c3217654b9ea28e0b8485ce45fb28ca0354c22dc7cb284351e999529848ba31b91ffe27144230216d419bc8b7f46630e0910b600d4f024681921194c16e20a5c85c2431b23ff90bf00bee1f10217300c78077c427b012310a5c8b864637221fc096c1aab456f0f8901ebcbe2503f9216b87a640b7f42dd016e44b80893e43242305c0aec198842eca237c134ced0e41041fca4e2885b505bfa16b83f9414b91ffc8c2e027b0f861160e87a1504107f09f0781dd4283612b543b8a355d759e8669021aba3b8200214b90b84887f025b0d3990a8a0546054702a3c080824f54a153cb04613a02082002245d08100896074783a581cfc872e495aa1aa5198c0cde02972f3c87ff41001122e8a5e44f3827bc09f0141d5ef1a1020112c0e8f074b01cb922d892b548b78cde987f010010a5c85c25eec21518151c0f4e43baa21fc096c927e0f4212c11e5f32d61ee8214581f0e07d21e2c87c6829723ff97b8804f67b730917435821ac9198c06660677819d87a68249e0802848c463721198119c046807632f6ed0b72d476491e8c5e0b353db45edb07f29d428f469a8fa82087a3410010a5c85c25ed0215140a8c0a8e054781f080fb8040402e3017241f4ebbd0082f01dd510fe04b6127aa5599ebca10d477a0105e16670f6547b2e3c461e880eee83e2a21fddefc100509188a5e45c3231b91ffc8c2e1a8fa16b87a640b7f42dd016e44b80893e4f82a1921182e057604f78176542068b17430b018c011be0b270a7605f58246214b914bc8b8646372f5647aacbbd0082f03b9d0f90b51f456f082080b5c04b605bfa16d40b7405b912e029c50127c8648460b815d80f4a85d95081a269813de08df768707f043d0a8209a8fc100509188a5e45c3231b91ffc8c2e1966a4178788cb51f5041016b87a640b7f42dd016e44b80893e43242305c0aec05d95081a2c5d0c6008df0593820bd131e04d504dd217d513de185a11ac241e750a3cea18dc85ae0627146f86b7a1ae10d728cc60332019981a0c068106ab026d909b493361da484d087ff8c31d167c86a64fb81b1e9e218f43c0f8c2021438aa1c590d8006c2037d0383c1bf40e161e728fc6961bbbba9e81a3e1c40428715438b21b000d8406fa0707837e81c2c3ce51f5d0400448ba14b91ffcbcf1444b01ce81d1e0e96196b2ed3477a012b5439721aa5198c0cde027b116c9e69a145840428715438b21b000d8406fa0707837e81c2c07c84200a31b979aa06485247a313816bc25c452e02319d0bfc0594058ba16350aec08470aa90c5e0c54bca486372f2110bec105e42ff017f00e2a87164717a1b000d840d8e0707837e81c2c06c61e540f164788cbca40324297ec491eb51f45af0319d0b2825c042bb0b1782e1218d9231a1455430081808d8d4100518bc05b902cc2166910ce2afe0918b80e127d07d21de801df179361fca18bc05b90633a2dfd6a468b0f0c78a166111f62afe0a5c8a5e47ff230b809ec087f025b0c98913de3c8e462f02c1d55a4319e09188c6e43242d47d4bf6248f42d80319d0b742ae6127d0634431aa18c018bc3c7d43e9097ec3f9414b914bc8c6e47ff2f164769a20215de80192178a20716464f832781dec06c205bfa13d825880e1602cb02cb80b280771596ba27bc256a8a874355235590a440664033301af80cf206b9092720e18297229791ffc8f9e108c213d813de12c20f4d25fb1e2321fc00a5c8ffe495aa355d0cd2066808d0013d9ad2414b91ffc87f07865048c449b81cb01d6c0ebb03b501db41d7e8ec65e1a818d10c6a8630062f25fb82fb014b91ffc84f665af052e47ff21b501c5c0e46027b0eff50bec1f4807d701fc80fe00ec607e324ad50d528d574663019a419bc066803e40f05d086a074208d03be58891b5a482002245d0a5c85c247ff23ffc19de069a069f0353c0d52359102e72307c0bd00af742bd260d0116c05b8440b2249d53428524051d3742996b0ef65086a3bf103e303e9c1f9e07e603e283afc6b822c371ddd3bec475d83e1c6b82087f0eeb3bd31dea0ef9d1d6c288377bb087f1def841786c24063443180985825881dc60a2c35c11dcf0401424621198122c3a7a77aea0ff1d8d3bcf1de98ef4941fe1fca41fe1fc241fe07c85f19147d6b83040042e1215140a8c07c207c381f701f7c05c607d3a15951a5e86984663019981ade06b209270469c666836121e9d0ebe659b36160fcd048c4392a1ca10d800d8e038901b68905c160996bc297913de04d1145421ba91bac86c0036101b840e2c28e3137d052e433125220663c4909d7a414b91ffc84f6025b2af386d32e69036acee5483d489d852f42ffc575c95620802885f08fd0dae436c21b690d800d8706c701c841c5c07283ec106a646a7233180ccc066203382b1f82462297918dc8bff028a08110711a2af90e37a41e850dc8d871941a31781c9c04940f3e219213ec085960cd207c6c38ac100514bc8715438b238b90d8006c206c381bf80e240721036e037e81c9c286e431aa97106a46a48f45bfa14b00c5c0588056b2158110ce043209630d3e469fa33180cc80cde0663ab1f992f30c78928035fd0d8c86c006c72085820021709085c04cc02b2a2efc2e74263c4dd4156008b2116c48ec8af69d93a18001e4c0f9e07dd83fbc1fac8a5e4330853dc76321fc20d608d674663019a40cc40cef033910ad8200220dc4c3ca301140c847627810a5e5d8921e580fa407e003fc81ff80fd886610a7b8ec643f9422dc493ea71122d905a210e28ebd120f40d870e57285590e287f29d67249390d72866606ab04ad57c64100175fc245e0802840e02088112094cc871483d426e9225ea0f2206a1b860c6886354fb007d549a3c249d114e84a9041b30de8246231b950783ad2550d07a607ab8a0f13d74eb8c620285f6031a21c851c8e86c00362835fc0e2a0dc71d680297975c884f8757f3ac7759b3a3a42fb018d10e4287224723a1b000d8406c506bf8365c1b5c06ea038a81ba01b8eeaa675a0eafe0b521706741614ba10feeb3a20bcabe669ccc406620285f61d608abe40f528b060f5112c21880a17d8137ebabf5d42a3f39160c3f5e1e768b061e750a5e42a0817010b6a04f804f783cbd283a8ad742ab03ff9116e0c26057d234f91a7e8cc6033203378198e9f7e74fe3a9b452f213e013de0f2f5d41a33790ce48cc6033481a101ace04e070e704014297226f9137e84c81d4621e89098a082f5cff0269c09a40f7f43d722918f07c14b961e23a5c5d4281e65148c39fe3c1f30c4170d05b53e29046142302229808a49c5a233a86624663a1995198c06640333033780d600688033c81a180d7204e01d2cba6f9d298917831b23ff9137c89bf42640e99928b6063e430513c285c3231b974b88604030283038191c0c8f03d72e3783d142e1955f230c41e5f0917452f2138009f009ef0797a22dc5c0e11143f730a5e45c3231b90c4206221d1fa842c0cc2154c4390a391d0d8006c506bf8371c742c84f81e8f0f4749438842c745ee7da0cd0d69240d2119d578306a946ab2355d198c06660334833780cf20668742f0401452f2198418ce8bff0390a391d0d8006c506bf8371c0e00cad20a5c8532029a029b8249cb742035ca35d90ccc06690332833d8233a89b673ee07ed47a3ae7f8741a924e435ca8ac10cccca16632e85f67413087e028826c28200a26f9137e84c80262820bd134e04d203e0a3d7d116ec38a1a1e868846630199019bc0cc708ceab1f858301fa165ae887f69cd0481092939ee852f21984655c319e0a5c8ffe5cf3a2b7809ec39d845ffb887829723ff909ec39d842b0a7738200a36990daa86c00362835fc1b8e070004df2cae909141fa16c1ed7de08028b8642a4015240fb407de03eb2c09c3ea42979147c0a3f1941a93f50b1418d60802848c452f231b972b2844d0227022781276074a03a681258093007354733aa0f91b0e06e906eb837bc0e200e27071b0393851501007039c2e6810a74149c4278a32b80cb206344cb2a391d0d8006c5038a8371dbc64245d0a5c8a5e42e1218d91ffc8a874cd0827390a4418c145bfa303c0c9205b50deda39b9163e3974031f235bd0d7086b946bb28ac1198c06640333019a419bc0d2603580347c1adc0665067b014e5186e8a3a05e7018b0124eac360f5319f2848ba14b90b848ffe4308830dd0d608d6646b3a3318199e06690331033bc1a5c0d3e06bd81a500ce4226d432b214e551b60bcf051d02ae83d08249e09188a5e46372e5310b5205aa03fc01fe81eaea8ae46c38389c0cc22dfe726007ae07af8e5044c9a9007586981c950d800da60ab389168246212504c9a9007586a81c950e4c8e4e436001b081b0e0da6037081b441b0c30f00cf9a7c59c6a0e4b00f440f47712338bd46c381b340db006e906eb837bc0e1a0e2707270e478723eb887200f380d4c9b048c452f22e190c6c8c6e47ff218100c0a0c0e03210e39471bc8cef433c233d9198c06640334834980d7c0d761c7c214880a740528052b027391efe893e4c84012980c6887b945bfa18a4203605b50aef063e8200a123114bc84f144efa2a1d363688ae0218828f8095a095f045fa122916fe845006d326f4d3064430614bc853c029f013c5139c88ae022808bf848ba123114bcb899045fa22b8116c04f14493a29589d042979170c8c6e466f2337d0ce28cc603320333c19de0d6f06bd81af00d2838871c48a1814181c064203d121984717a8d87717914eb0803048c452f21b340db00dd706f78e2a8150e9b1b4278a14706f1204ad07bfa1229588286d643121ebd848ba123114bc863647ff214880a500a5607bfa24f93210093f031a21ee5124e8629080da0d2848ba297908a008a604e72249d0a7404a8363728ae46c383938200e99361afe86c64360036380dc20e2f6f190a5e4330b80d8583aa86827404b0470c08cde466fa19c9198c0664033481a101a1e06a903468359c09c00b4f1c392de5c7ff414b914bc85c2433089dcc704637ca07e7081c0122c88b7179021ed108d2382442f4828e86ea8173a169e0a5e5c1e819844ee607e4020023ff96f2637ca13b403f381cfe07e24d02266d06b1c0d8713e2a2459116e0c2603880389c117e8460530d8106031c0273e47bd210a00852275330ab277455130400429723ff9116e0c26045fa1181114c0452139f210a0085238244663034980d600c3742b8818283068a48a43512297c0cd206893c1f37f6122f040145c3215200a92041205d301f5115ac86fe438021c050d8006c506c7036f80daa0e47037209f1550dca605137d052d3e1f040143a6855310e42872247232391d0e4886c003610361c0d8a0d8e06bf836b80e180def07138371c0dac187904df2556d3e2c33bc0d080d0f1abb09278200214b914bc85c242a1027bc09f037cf4677a19e10cf2867a4663019900ccc0ccf066f01a040d10066506ab03438256a0f2f479f813801e748b4f13b4222dc563eaf205be7210a00bd246da6f8e3cbe080088bf4807a11497a2c31b90c8a37910fd10f4702002245d0a5c8ffe43d101e701e7e0e6705a78d6381e7cb7a31bd383ce96f4c27684493a89310a4a045a05b703098117e8452139f2213c08521863425621a85199e19fa0ac2d7de1e74a7684453144487ff233790ce48cc6033481a100d520d67027004ad41e74a768445b83098298a860a186f07da03ea22d3d3b44123114bc896e025c093e85c326c1c296826fe09a2047a147baca2c245414b914bc85c247ff814546ca407e55b35026b817fe358e1b56add350a620a67029b048b919de8678433ca33180cc8066603460347c1a2c0d561ba8a11a46eac07ac44f7866d03512048a557c8239850dc863547b7a18a40c483754027f21739295e85e90a0b0a5e47ffb74a82e121770176e140214bc8fff048b298bccda429791ffe370b4274098bdba0c1005170c881704230137917ce135a277c14ba0802848c45c3231b93eae9a010cda07af01b0e048a448b21b980dd206f2037a8dacc138c371b0c2186b6550dc8635446f011b40840084604238636d2ace8ad6425701b0017cc2869438a81765193e05e237b5040142462297918dc8479047b82198127c89be42520371d150e86c50296a391c0cb0a1ba0802848c429722979170c8636463723ff91ffe07ac5b09227bc1b0e1a010cda06a243d780e4e02452245955f208e602348a1b90c6a8f6f4314818906d662d3803df214306d8c36ce0417a109808f208670433024f915ac89be449f81290178e06e14543a1b000a440a57038a819210bb2864902f3067c90ccc0679035c835f841a441fe11bc046d18bbaa1ccab3c10050ad88ad74423972b8200214b90a6405340927235bd0d7086b94663019900ccc0cde034601a041a3e06650280214153e54b6320802870153d6a3638108c06e4137f0401424622979170c8c6e5b432d84913de0d870de4866d035121ebc0727024f909148916545c0abe408f226545437218d535b28c9f046f02118108e06484ab3a26fd0c5c06c0037221bf00e2a0d8e02eca1c04de9410011ffc8fff03d62d6fc2204117709170d9c5184c08b717de022fd0830273e4214810a04ea610f65790246e43584100120da0460483fa116131ccbe315728504e14bc854212c4a1c950e4c8e4e439421b000d840d8706c7036980dc20dbf06c3038b80db4048a448b295e80802b6120c61240c1450cd79d09d032d74297229791ffc8fff02fb017e80bf00bee095aa1aa50d548d5646aba27bc6c248cc60332019980cd20d87066f033f80d180681068f819e40cd00e4e0917043444b1204604cda06a24115c048a448b2abe42d2a08e6023483dbd0c68863543df218a40c48050c1b0d841fd115e0a472afb052e451d041a8a23cd8551fde35880fe1361043fc8d6203f94297913dea14a6928cb5e1ffe0c3b07fd83fe908028a5e4330855310e428e47439221b000d8a0d8e06bf8371c0dac0916596ba17d813de09bf44df221190914d7c51876076c07df83fec25843d7e1ffe35ea43ec83ed914bc86611aa10fae9af3a29790cc2d78a1ffe0ff603fe03b3825841eb21ffe35dd43b283b396b101d8a1ffe35cb5ae724a446bac8fef1ac40ff687ff8d74927fcb5b96b9f0fff1ae2045e96b101ff21ffe07ac47abb5888d73ad6f10fe007f26a1f0fff07fb01ff1a87c3fbc0ff2117a1eaf358e4d7c105e87ff81ff0220e1eb20bec35b91ac735b687f781fe425823d5e6b640f5643fa81fd0960c17090c6c8aae1acf043446b4835a5460301eb544e0a49f469fa4bf891741fc895ac1aa51aac8cc60333033780cf2d24e198e86654334219900ccc0669069f834dc1aae3591113801eb41ebc4ad60b8486364603056d8d8606be03db07d82215a3cbe1ffc8c2e3ab70a5e5ac0a1ce80e9014f7033088c51aa14123118dcb54e428b01468146c075a03c203e781f3e07d26ae504e05c0f0cc6033301ac957dc29790cc205151aaeacb5d256a86a946ab2355d28fa8cc60333019a41afe8cde033c819a00d8010ad037b07a0c3d34cb5d14bc92b54354a35591aaea8694663019980cd209ef066f019e40cd010ad0f4d351a1a938c34da9d4355d206243461b4c86d64360036380e2a072503921f5e90670871444e28d8707270d4d038f034fc6a6d0a5e5a978d3f00a2a21c51a90227186d321b590d800d8e038ab528852f2145436181af8195da1b591b1c072440bf0a5e4513829790cc28c52091886d80713b2bf86c383ff9185c832e0c9085bc0627058d852f218000ed2079203e701ff80cc205151a7d0d3f01faeb287495aa1aa51aac8d574663019980cd20cde033c819a1a75c14c8249c86b8435d21990199e0688068710c4856f016b9a6a4d3a06576b2d7495aa1aa51aac8d574663019980cd20cde033c819a069d40fd74868a9d982d70cb303d1410d465ae92b54354a35591aae8cc60333019a419bc06790334349385c3231b90c08060606478532d1c0ca2740e09048c45c3231b967c085f61a5d22eb8175e064503a68190429ee154c4390a39190e4886c006c3836381afe0e1e071381b5828fa0b7f4f63048a8200a1231695a844902268227c0e5a0731073b039ec0e92074c1a4a33b99a52218000e90076903c901f381f7407fe1a4a33718200a2e196920854402a4015241cf40eba078703e180f8807da07dd81f80692407d45a1912b5891733f78583049a02b4cd210690e348c53c487e4852f2cea40f8c0a27688d33f216ff078955e28223d2f8c100514bc8b864a7b8d17112ec04be04bf01cc00ea0078503c303c3c1e3c0f2603cb04ad50d528d5646aba33180ccc0669066f019e40cd0346604dd227bc215a3bfe0dc28dc646e3a1b001b0e06c503928389c1c8e25c416ff33f11a2321ce80f080f8707cf01f48256a86a94355235591aae8cc60332019980cd20cde0344034fc0cf20d370334342990e288c5044e28d8707138393816fea5c44390a1c890e4886c00361036381c1c0708036b02c3865a833f44f8b06a946ab2355d198c06660334833780cf2066867f3048c452f231b968348516028d028d80eb40499064386b44215a147d03d3227bd434c245d14bc86365a06228bc0a322d3b5067027bc28fa2852557c8361c55ae18d614bc8b8642b68cfe51d8e8aae1138096cd419c075445cf051f413de110d1456aabe416fe8d87072725c489170434408c09ba9022ca642848b211b9949cab6049f4123118dc85aa05bfa1c491c4c8e27436001b081b0e0d7f038a836ec0da80dc60723051f5728c123118dcb2d619e2a16a80e8a076503c703c781f2c07d903ed03fbc0ff007f903fd02dfd0e248e2743600361c1afe0dff19e38cb5c3f242c18396ca0d60802848c59db21134113e072d0398839d81cf6074903a60cb5c1cfe8a9e0583114699cfa14580eb4078403c303e1c0f880f9e07cf81f481f4c33a9196b87c68583017050e248e2743600361c1afe071506ff872d92b841005170cb36b19b88ce58671e854802a48c0c43ea42e1918dc8621062301fa14b168b066573338719c5a3c980f2cce166710338559be87e699be8fcf84bb0ce083c44c11866fc8fa74583094b822708d8750ad337c66f3252e5aff07c54583094b988142979144e3372075f0be31086a141d65a70b0651a50b864637218100c0c0fce4583286699b2218000ed2079203e703ee80ffccb5e080085c259a8a102812ec04bc04bd03c1c1e1c079103ca01e540f1a955d19a983bf965ec297a1ffc88b7511b0400452f217096666854402a302a380eb80f0f03e101f701f7c0fbf02e30145466680a5e47ff2cb4d13de0f4e4613089c11a7c8d3f4663019900d6006b82bc104354c3b332519970ccb10f2c07e066210f2607ddb31099938cca06620875065af0eba65af078507c33310852f22e1918dc8c3b0310831180ed807d107fd81fd90a2a154c439121b080e100b17454b02ab8572815fb08688565852f214546614a0ce0a3e8a9e1969c29790b848636597ea18040c040c7b03b404b24419c147d03d6a27bd969c297965f0a0ce0a3e874bd969ccb9065e6be3213de20ce0a3eb2d3848ba14b914bc8636451781464419c147d1969a27bc0f4aaeba569da22dc0a704aa2122e8a5e431b210d421a28cc7433201a2065a689ef15ca228bc0a32b4ee60acbe321d1e0e96407108de2a9d048c4de4881c0438a048a4df4093e83e2af8c8246236991b4e86d4436001b081b0e0dae06db0389c6580120a16ff046e5c9d121316ff06d8071383939424c60cce3c4cadc200ca1743844cad42e0415b1084826fe15762dde0ad88ad744df226fd08680424105f048c472321c912a948d8706c70389c0dac53fa170c8d7f4363261810d800d8e037f038bc3924056c456ba2a7c17cc17661b4c86d5436001b140e2a070050cf04014246235fc1b5c73920c2813ca14bc89ef1eaf123029a70da6436001bb04fb47eb57c44bd8940d243460cca467664de170a091886d803730375c1bde070d0713838e862e224fa0b8085b02483040042e122f580bda04cc0af98579c0aca841e102d06624af9a4e7d198c0bd6269905c246832341d198c0666035481ac82434173a1ebc90e520f90996023b17db852f217090c6c8ffe42b08c6f10c3c0c3e061f8188018f40ed702e2817200cc22d8203f6215f8231a320c448ba14b91ffcb213030e23098643a84b6043f0c8e90cc4866546630199819bc067943db0fff158faa5785b120cde466fa19c1306a89b64663019900ccc0680067f83538167684005910813410804055c021601311120e88d635ad04004a02a23b81074241e643286a646630198990c43ffc59fc3ffc19de30dd433821998f35c1ac11ace8cc603348198819de067261bb0a5e428a02ffc54f0c80a0d608d674663019a419de0672361b0400429723ff94c9a1a044d4481df11b0e04b6072b8c76d0cc48cc74332a33180cc80666066f033f80d1806b003408347c0cf2061c4307030981e8c8f5e569c01f01638007f55010052710a4413624503a10b1681410011ffc919d158fa3d1919bc8cdf4339233180cc8066903400347819fe068d06b3818710c1c0c2607af2b4e00f80b1c003faa8080293885225179052e44770281d14be71d60a5c8a5e42e1218d91ffcb19f43008180818f6076803308b6081fac857e030ca1ac11ace8cc603348198819de0672027b029790a282e7c091709934599cac7e14bcb16e43ac819845b040f8e58628463587c4c36d87a41001122e8afb17c622318118e07604483a4645437cbe315ce89da240d214135ec5040145c3236180da80df706fd837fc1c5c2ac44c2c2245909149c9218bb820bd10ce0ad645e385558200a2e19102e0847056b22f982b046f6452f426d961c0136a1ffc89ae0c728b5fc62d0c59e1ffc858162bf052e452f23ff90a2826201544a13d815f6c3de14bc8ade1897227bc0a5c8ffe47ff813d840d21b1e0fe50a1bd0d6086b14663019900d78314c187a0b3f82002245d0a5c8a5e463723ff9118e0464028a02ffc34089a89157c8b4e01b0e0635543723abd1c4e0e4e0312018a461948a0743248182814be06484326a32bd248c1001122e852e47ff2c449118c0464040381d5109e80c261437a1ac10d628cc6033201a101a1e0cff0346814b9116e04e00276253150eac8a5f0f351e45829723ff9621004f617aba81a461e814f717de083f43b8c279d87e41500200e925038df063657a98ffe94110f8e8fd68ae50233abe2254f0297a433a297a61b62f6248ce8bef1497cc36d87b43f598764c3d05f1c3b9e0a5c84b608ceaf9a8f8109bf86e3038b82902a8e33e050a5e43b003e385f18ab9408ce83bbd144e83f6116ebc822826a7661ffc8c2630ab04004e4f05c28f41052e8a09848b958fc19890cd08cc6033481ac01aaeb34214bc85403da30a5e42a00401d0e4a8e4e439421b001b0e0d8e435d0d1e06b787a0482d429790cc2c30a24283ffa098a04c6379d0401429722979170c8ffe56c1a12045c78125218228beed12fc097f03a801e141e4c04f6182aa10d460aea0c9103481e2528260a2717de03bfd13de12994370a37191b8e86c006c381b140e4a0def036a8391c4f8a89164473011a460e48cba0299014d014dc05380927235bd0d7086b946bb22ffc0c6aa86e4663019900ccc06690312018a40cd80cde067b81a300d600681068f834fc0d4806a8068b0351819ec22670282852bc09fc1e060a5c9f7f435821ac51acc8cc603320333c19de0d6f035e01a50245c077e43c0a2ffc0c6aa86e4312018a429be0f0642860b10514740a3b330f14e1550d304655ca10d197b103c5960a2aeac578b26a51823250705d4c1f9a1047aaf441dfe88ae174b8c0ed39149dcc3c4c10050a5c8b8647ff215200a920eba07c303eec09ecc0e2245c060e0af3ae918afd8ae50605e07d45818abd89086ac09a0fac888f604f052e48688a1c85858af7315cda7e6812ce990a160c9e5214bca0c9103481f5128260a2717de03d3d52ac300b43ce214b917fe0ad6437f237fd0e0086c006c381b140e4a0def07238a1b929be07bc42860f67829723ff95fbe8cba0299014d00a70124e46b7a1ae10d728d7645ff833180cc80666033482b590cd80cde067b81ac00d020d1f069f81a900d500d46067b01c010e02a2670362836380daa0e4703720122950dc89be4473018a409a205050f79286f4fe501ac10d628d66466301990199e0cef06b781af00d28122e029722ffc15ac87004380a1b141b1c06d5072381b900914a86e431aa26f911cc0a0f031481890099007bc4282a297d620c9d31653c14b914bc85c2431b23ff95d3caf9e43008180818f60768027b030d95cd406b046b3a1f99198c066905830198819de067207eb248b8563e843505138b9ed07ec46345e382f1e17a62f8f97c9a331819bc06b002302b34108b24e3e0cc406a9158fa47616684be310f8a888f5e4b0ffe57b987eb4574a040042e123ff908c08459045b099085eec8cc60358018712ac28c1f06bb217390cd22079067b2f6382002198819debd8e0800852e47ff232ec0a70124e4cf6835bd1aec8cc603348337819ec0460422c822d85342205a0a5ca06917aba14e0249c8d6f46bb233180cd20cde067b226d831b23ff95782922e4677a33d93d840cc6033481ac01aec54aa086a09ae1792855745e682f4453b9941d8214273e824626f244ee607e24faba66d03d780d870245224f91c4e095e05bfa16b87e3433f80d18511e0a5c8a5e456f0bcb50a702ca7149720fd9437a1ac1198c0cef09170b29c525e83f62600297a14bc87c5451381e6909f099361ffc8c2613af0ebe4447aee882b0810015dc884350437810f05dd0081643312331d0cca86684663019900ccc0669034601ac00d100d1f035c8355c2aba09174246214b914bc85c2431b29c5d145c0a2f028c014645a7689ef0de4866d03d781e8e049f2245909148f7643d8a11a411cc08f6028607994140e9c9f0f950917452f21248144eb9ce08008917452f21709510a2ece44630231c08c80492040381018091c091f0513879102bf60ace42b322abc0b9c95a80d5309174297229790c6caeac4517814641f1c8a27175fa14e042b0147d175c227bd5ac429795d7489ef10ac051f575c41e952368b4ee09189f574de4866d03d780d87049f29f151c4e095e05bfa16b83e44ba9857a21f9a174b848b82bf6ba460a5c85380927235bd0d728cc603330199574e446345d32ba3a19bc0d2f5d23269114bd0a5e4513ae8f8677a19e5198c066606978355961642b395b40159a523e51f614bc8a2717380b9f50f9a2e86456f07dcd578c3e394f5c8d87036a024590f9085ae0f4e2527c2e0cb9c573d4297909f01e865cf09cc95ced2e580fb987e2856f0507507ec81a4a09c10015cc2245e5cd4b99209188d7f4a14247a50d80095e361105c2431b23ff90c02060203b4161e82002245d5cbc88c60463811916b7c832422f42e58052f283f513de1ea6395c27ae46c381b500dbc0dc607230b93048b43ae8396c3afa08aa2e4014bd0401452f22e193dfc84f8082f098590c688b9e05f381379108c263e0b620a3e129f06b943331f638297217090c6c8ffe430f030f80c40063c063d03b5c0f2c07e002e2817200c7004f61706a285c0a6c0a6e057f8b8680a5cae224a3eaa331707c14b914bcae08560103d7913de1bc90f472e0f821a83ff95c1090d1421e0198928a80cc6061d2357c5bb2305a0f74850c0f812dc9421a855745b0e2e0316ca0fcf829723ff9184c052509d90917452f2110021a2886f021e01989198e86654513833180cc80666066f01a300d2a0d2f03408347c0cf2122e16ec81fb15bac08bf42280b799094204a0517b048c4873a12a00a9c0ac7455701fc90feaa1c502d706c30127c846e37630a5e456f0a9e107ec297908bc08b70cf823d79133c093f04f7866d03d1c048a43e022398bedc55745b242d9656dea48b919de86794663019980d180d2f0332ada787ff2b6ad0cc4866546630199819bc0d2f06af81ac00cf204614230215995b580579060b0c3690f5891796cea19980d1c069805672100153448400441d8107813fc1eea0800846154f304608200219c00cf20460422c820593752a6861f9e888f052f2a9e1326c3ff915f6058102c101fb153b63f3e0800846153db846086832a570683c3ff915f60582113a8fcf8a7bad7e92ef22c18395c724a160c9f32080089175563a2bec585a843516b5a2318118e0464024901d401d740768076b8201c080c048e048f9e60848ba14b914bc863647ff2b3385a6e8a2e0517814600a32078507c301f401dce84f608cea21fc0cc48cc7433421f15198c0664033482c180d1806b003440347c1aae0f8e5668229b817fe2d3b44f786a2455f22d381437218d51eec862903120281d090404fe0f6307a54951022dc2764b42852f414b91ffc84f60297229790b848636566ea1878187c062003cb01f800b90077c443f0467510fe043603312331d0cca8fcf4663019900ccc0b06066f01a300d60068103440347c0cf207ec567da14c814dc0bff168101f01133e28cc0f0783d7913de1a044d008abe41b0e286e43730393961ac4d89140e899e423a022dc20de88a63f73052e452f23ff90c388c2607af226781e8c8bff04f7871bd44901a0106c38abe40dcc0e4e14372b0d40f80850e09b125f6d0a440a5f0241023b8293884fe062f07b682972b0dc57282cc54868814e0245c8eee4677a2c18198c0eef43581f7f82e12535c7ff414b90b84863647ff218040c040ef6427b0a21c8cec14b914bc8ffe427b0b0dc1dbe077615ca0504c21a20eee458303bbd594e077144f78b2610ee09c6f45ff8680435120d87157c81b981c9c286e561a83b990a181dca08008917429723ff9184c110208bb822dc117e88a602290249d4e7c8525021414f68200214b914bc84e804f78b1d90a6405340927235bd0d708bff0d022680435120cc603320361c55f2068c068f81b981c9c286e431aa18a4586a062407732b0d8102c8419020d014003b9412310a5c8a5e4fbfa1ac10d628d66466301990199e0cef0348835bc0d780694162903b990a502c58029ca1dc138de8d87036c037bc29388a874653028f838e6293e14bc851c0543a37bd1b0e1c6f0ee10a5e45ff8681135120d87157c8a1b90c6a862903120b1050a3828694cbda295814ae05bc3cf909174297218d91ffc8539452381490124e863e42d69c5895ca119d8e390400852f213440a5014df062f818c409c41f0f3dcb118d585728a00b850400448bab06d118c08c7024901da01dae074e4f2d874501d7c9d0f4583019d93f661d820a5c863656000afa518f4077c425b014b9581e866246630a3354b5414b958080fcf458301fb152bc2b1f466f2331819de28cd5435052e5466ab7a88d3a22dc8c5c14b90b84863647ff218040c040c7b077b230d9096c06b046b3a33180cd206620677819c8561aa26d05370287c5786961123af052e55ee23e180eec84b615f0229b8249c91af52d52bc103eb22c1854ca1f520a5cabb3429b029b857a80ee715ca057ed5d2414b9143e07b1578f0ffe4331219a1198c0669069781ac01aae666a3e50063250dd2a6515e0abc383c4a2c1878b41ed1160c1ed60c6c8ffe50348aed5198c0cde0358089b518748cf64f61018288d6433bc1adea5c60a5cabad43c283b7d096cac1e51b861820a5c8ffe55c603b9c572815fb15d2214e04f8448ba0c6c8ffe55cd83bb9160c0eef51580ac7d249ca5ba0b84a07f10398159908c28aaf08b80cde8331219950cd095f34663019980cd206b02bfb0400448ba14b9096c2b69456f02c18560e891e03e2aade90cc48cc60337033780ce8046148e2090f82002adc90ce08666034c02b39509811cb102d04004230a118140fe8459034ca2059199e0836517d2b6215788abbd220411770883889309154245d0c6cab074517814600a320490063b83e3956a607a54951022dc08c092a709d90a5e42740ac9d0cc48cc746630199019bc0674035801a041a3e0d3f03540118508c0890e422c81e6913dc224802e123ff91ffe09ae05ff8ab9d4ab02af906c38680450dc8e4e03148537c1eec88ee0503216e0133c85ed05eb015e90ae230da14bcab1f4338219980cec09ef03cd2892158f486702004243917fe25581573aabe434020d871437218d51c9c14df07bb223b80f948c5e0318097ec3e441ac91ace86660334819d80ce4abce122ea96a4663033bc1ade124e157da359d23ea06690493a19c894943ff94f7218720e428e47436001b140e2a0dc75155090e555f090f83e2a88c87c74a5a9198c06620677835bc249c29710ae987e292ac1c6f85c3231b936da0caf0c60a2ddd0ca4863002ca015d80bb28b17438aa1b00707c83b452f41b340dcc0dd707138393814bc8c6e42d70313832d20b7f4c60a93f50c908659029d1f2c948e8ab09555c361c1c5c0e4639a70f8603e681f4055743b9e080084614230220d8904caab40f8a887f144283e39395c27ae46c3839184b1a1f22143e1ec6198c0cde20f90a5e50ceaa8982002245d0a5c8ffe554922318118e0464075d01da01dae0807020301238123e074e4f2d813d855280ebe49b60956024a479721ffc85824285052e5520214d40a6c0a6e153e01df01dec077653cb2a8646c3836194ffc37bc1c4e113842e02123114bc8c6e514da4561196c51d60a5c8a1f153001ee953bc13e07a341005170caa6e42a4015241f762a6503ea2a4b136741ee054ca291f03da2956052daa5f246c38a49d497c3ff90b041f9a097d241a944f410d4120c119d443b010d810fe06624663a33180cc806b003520486854962a4f43ea2a4b149ac1ed14be4936c06c3a9b282e1218d9187c0c3f03f003f3d17fe13f412f382b5d38cc1fd60a5c85c2431b23ff954288c3e061f81f800ef884f6025b0a889086a119d443f8331d1f9e86640352097c917fe13f412f38361c15ae87f54713815580b2085b50b81125214b5233180cc40cef150c81fb152bc21120f751cae13d72361c1c8c258d0fe5052e42e1218d91ffca9eb4300818081f760ef6427b012d853ec2a0614ff07e687ff21608186c86b24a2a219982396515a4ab0922e14bca91f14b6a4fd04ab009ef0e58aa4e83d6c3ff9086a119d443f819890fcc8cc613e601ac01fac8581186d052e47ff2a71c0eec04f653cb041c417b29d8548f895601ddca8924e5709eb91b0e0e4612c687788e570a38d30f448b9136c2979523e29cf46c3897c834088eee44f7850703b8c29794f5c12520777a83241ddca96d427c0770829723ff953468435027b021fc233a8876021b0a6dd526a8dff46c389eb824a420690fad291f14d92361c4be4141d340927ae0929047b040d21ea214b687e28200a36181b8c0dff071707ec4105ea8e3143584de88c6a99d94260816848ba3ff9124e8aff20d5052e425b299a864b85398200a2e191ffca95814c2215200a920aff14b5233180cc40cef06b78493852e207d653d72361c1bfe26ce03ea25070ae9ca5401ffca91f14b682bfc52d48cc60331033bc1ade124e14b88574c0fc49cae13d72361c1c8c258d1f8d063647ff289b53f384a820918a5580fd6248b82002245d19bc06740230a1181121e890e4250020d8085404a921cf0674433b233180ccc0cef0338226d94a32a555497ca4c052f429792838128614a5a96014a643ff915fe08b708bb846092ac141d852f213e0523e25581421a923852f23ff9525e941c149c813e0524685811421a1f5827e81cb146c3a92793d72361c1bfe29284200a2e190a90054902b507d484f78f4f852f213e013de3cbe17fe06fe46ffa4f30380472c4a0ec9eb814bc84f809290441c2204117711368f3b836324f609ae410050a5c8a5e45c323ff9097c097e03a801e141e4c07960207010441dbe84f614810a42527b489ef0a0e0eff9483a21fc9ed44a6527b48dc642b089ed544b410d451fc8bff147ca8fa83c4a1121512ca7b50d9113cf1375260414bd09ef5151047a02452489828447b202e1415b115aea8ee4212017952b24100551d409bb421a082f85c32a38c0ad88ad744dda15480be8176632d42e1a0d6086b24663019980d520d07266f06304b2f04004427010a457d433180ccc066203548341c39224cde39a48d8706c31e7e852f8a0682972287c3dd435fd1b0c86c643600361c1b1c07210727038bc20bc06354e470634848728718503c33b8487c13f83dd44d89140e842c133d0a1f0f71048c424526f25432434991a4e8cc603330198819de067642250d8606e3038b945549624543c26f9424826fe14bc8528248b210814bd0a1f1d5d0a1f0f730c172991085f105f086609ad0566503995f08200217091ffc8afe0afd8a1c840f0204c0acd073014428f1685a7872e85a7874e87ff2a210777c2d183e4416883e44168878bc309813ae92404344246a8927416883f8486bc61b416883f942b7942a416010d6446810cc486654334233180ccc0669035801ae41aae0ffe457f2717852f214a0284c29790a28630a0d801bf21ffc8afe0afda84c94340ffe852f22ffc0a2818d208682b5e0e2a176650ca297a0afc7dfe392495aa50bc532e0a28680a095c24fa0802848c4233011a00edca1721c0e90c20b830ec642d701684153c058c48e1913886ffa8278723258d87ff21601117436181b8c0e2e0a94a4178424826fa1ffc8afe02ac05668246231b90b40529a09a818563dcc281e0afc1d021ffc858202c087e2899b183584478e5e852f2289ce37c123118dc86d80713841e90b5205aa0b7d048c4637216a416ae0fde42e0a2a780e248e26436001b080e2a0e070a1894cb82d7017050e2486c0038aa570852f24634503227de43e701ff940dc14a0a20429795026854102a1029f809f0278903d1278b85c3231b94fbc86000302018140c0c0c0e064701d200ed2079207dd0a00d20f4a7e21b5d0a5e428a09dcd0918852e452f2198417fe27ea46c381b601bae0e2702e0a17010b6205b5025b024f912be04b0027881eb9220e119d4e29040146c3037181bfe09be456ba15b1086866260d800e060a6587f188ce846082462297918dca7d042d4816a84fa8278945bf215013d9c2979150c0a7f13d985be852f29f3114fe278d20f50a5e45c329e2d4f3a854005fd02ff8e57c297909740a2709150cef433ca33d9198c0666033481ac01aac0d762ac506a906b79561841b8215840b4361d3d742c193d949230713c96004f5c8d8706ffa6ee8727278e8200a2e190dfc87004380a1b000d8a0d8e06bf81c540daa06e40417a122910cc196a137d25de52c00401d0e4a8e4e43600361c0dfc0e2e4ad5056a437f237fd0d800d8703928401d256c36b94bfc1b624b009de6086826fa09188c6e42d4816a81e3c07f803fd01fa516fe8b0603892389d0d800d8706bf81c553bac9dd0495a9cae06c3837fd2b6c980852f429790cc2270613b4239dc1d6e07c407cf83e980ee884ba4cf50a5e45c329d75175c0baf03a681db80fda8efa4583012e9366c29794e968b060777a1d841e2c074103eb03f5c09749a0a0d1086894332019a41a6c06a202b698348881122e852f22e1918dca73b4302030380e940ed605cf831fc1fae8ef7425d269e82002205926c8110a08028a5e45c329cb10a900549039f01d780fac8776425d092b51b0e0dff0447856a852f29c9109740e9e076f83bbd1cbc26f420f526ed133da71f852f213c114ec279a0802848c452f29a050e82840c024b09b7872f45584af9c22d808b2439e116e11df4230215b5424e337a170c923c4390a1b000df8071502b001765153e15a609188a5e4637216a40b54074503b303c780fb407f803fd01fa50ef28b06028a816f90e24a6601c4f0dae436c21b001b0e06fe06c3038b92b6c100509188a5e420a8105808cc08ce049b83b580edc0761474f22c180a2a1410091105150a080223c17fe25f2448b297c41b0e0e270727044e10b80923c439121b081b3c11ca17fe15a60a2a154c4390a39190d800d8706bf8389c396c05c142d8954a8200217091ffca68413318118508c0a690045b011644c8413301356a307c2ac285ce49cf81ac9102c866606839215820023ff90c3895f30359220590ccc0837294f06ea46eb21b000d84071206d781c98fb2c1454111e0bff12f881e8914bc84f80a83855280c6aa62e43142361c71f4145513ac35bd0d7086b94663019900ccc0cfe068301a040cca0d5609982249866f27dc0fb741455327c29794cfa0eef428a9d008e570724930f499dc52f429794ce48786078b23b7d160c0515044793da933601dd01dde8b060e570724931b429790a2a0a5e5328a3e3d160c0f365331013e108c4997023041bd91bde86c006c3835fc396c97ca122e906d022c099082660133d08f6241a8493c2979111e09ef3405227545830223c4c401f574d0087af040e01a8906c381229122c870d03880389cc4741001122e8d5646aba19980cd2067903340249d20d4205a1e769ea244910774077b83b7c1dde8b064c3d0a5e47ff813e03d0412310db00e2702e0a17010b62093e4aa5025780c6a848a43142369d0d841c7a14bc84f81e7725814bbd040052dc85c28246231b918fc05b00f630b7f8200a2979170c86d40370037181c5c0e460f7f25d61091485d9431aa27bc0bc804de44330283c26b413e03bf415000a8410074392a39390d800d87037f248685c3231b9189e0c4e24fb048c436c0389c396a170609f03cda1bfe72c60b5c0a9e02e0a15b12484389e3e908d870727039584b80923e091893f40e58a361c0db00e2702e0216e40b747d86160c975214bc8fff03c203c7d0f24079503c522c180cc21cae1256a96001b0e0dff4ad50b864637238380e1407150392816180bb29f5b02cd21898920c31b90c6a8634462712388246231b90b7205ba0324224f9189c53220a8a0546054702a3c080805c94ac30b8646372968c0c6a86344627831380bb29281038aa1c590d8006c2038901c802a8e2dfe170c8721439121b000d840e0e038a81c20161c05d9462782a9858bc35fd1b0c86c64c4ca1b001b0e0d8e0390839381c5e7d7e0b5c1f0740bf05ae054f0b17852f231b9197e065e0c9121d54fa402ce83c6c4824483c95611b0c91e946c381b601c9c1d022271256e14bd063647ff218f91ade8cc6066f01ac008c2911e18750a9e0a189751828918e985c32956032d4040145c3215b115ae8a9f02a8073602ecc638c49f423b859dc95514aae922e433c219901a7e0a5e44f7a497924a07d591950401852f2927c13de3d3a0a5ca4fb1297a12d84a14a5494583072b8495a8d870e4924a987d3a15951a5e86984af3a33180ccc0cef06b7819c008c08917431b23ff90c2208b6031f2249d0c92093f127aa41791f5c8e2e42d70361d27ec94a83bac72d9160c0d8646c3a4ad8297294650a7004b50917233bd19ec8cc60334834bc0d600d7602b283e9d44ea8b06114f87d5928529455160c136c396d0fa742b2a34bd0d3095e746630199819de0d6f033809424230492143eac245d0c6c8ffe4308822d80c7c89274324824fc1f5c85ae1177012310db080e60bec249c03eaa92c81f4ea498448ba14b9096c24e102b2234bd0d308699466301998199e0cef0338033b808c28460445b0249d094022e7121f09174246231b916740fae43ec216b8438a1f4846c38389c1c9c0b7f42da816e80b72093e4324224fc0c9222cb0493a19e119ec86640334834fc1aec6c1a495a8d871176892f916740fae4fa407d8848ba15910d30869943330333c0ce00cee0230a243d0940233d263704014583092b51b0e0d86465506d80713839383ec844e21c8c1858431aa92810e4a86c00389017050b5c3eba3eaa3eba44e088b70a418d3e829722b78492884b6124b077591380f4e8a3ea83387d74921514bc84f81e6f05ac16ff05a21f5d0c6e471383938a2c4361c1bfe921a0a5c8636429ca47fc8b747ec4a40c8e69086a239e123f03e9d10fe20fd0eeb0561079ba90b048e6924e435c235d90cc80669069f833d91dec3ff948be0f4e445b8309844e08d3e469fa1a89198c0664033481ab40d60068503448187109c009d7426c0bf691240915d0d708d764332019a41a7e0cf64777242d469f234fd0d408cc603320199819bc06a6035681ac00cf006a51223221f817ec23c8453f0917424621dd53ee6a43746c381b600dcc0dd70713838e8474c0927425406e6449f41b5030b0848a4314823981ffe0fae459f871e00b241f62340a8e320c6c8ffe469d234ed0d3c8cc603320333c19de0d3e06b78337c0d5c06b1067d035e844e0124e07a72892048240775443f02fd80c38970d18750917424627dcd47f40927514fa12a0116c05f60dcc82bd94096893e45b7019241b5c86d843ec21b001b0e1b0c0fa40385c0e24716a0a5c8ffe449f82298117e88ae11f4a361c1c5c0e460e49018d5455886240305014780b5a19360802848c4297229790c6c8ffe436c036e80dcc0dd706f781c341c4e0e3a11bd824f90c7c8a560aba019240c14051e02d6883a12884177504a3219354220882f4234818900aa279d6114c08bf445b83d3938de8d87036c01b981bae0e27071d23a6913803d39122e848c452f271bd1b0e06d803730375c1bde0e27071d08e98124e84a8045b024f915ec8a3e02da82a1d14ae7b6609188a5e449f82298127c8574452b016b0e3b48e541f4e887f0a148775879ba26b846ec859c11ca21584a67c3e9d0ac88698433301680169e06700aa0131b8246229790c6c8c6e47ff21b601bde0e4e11bd818f90c92060a032422b9d14ae05ac11578a87831b2329818de1ed942da9b0687ff28ac0249c235d11b4219c10ce4a3274333019a40c220d5e06b382fd830e4245d08c08461445b02298124e8cef466301ab40d600bf6453f063642b088c6845348cef433c233180cc80cde0673033f80d180d2f069d034fc08c2898702b22159544e008a602fb03d3946781b06431f216d40b6c0ca603ec27b651b0e1f481f5d063647ff230b80c1422200573a16b00c980fae519622ce80fb09f4846c381c18160e44e208d805001ecd04440447082f866306ad831b23ff919bc86704339233180ccc066906b7835781ace063e45fb14ee8297229b9189c1c491c4e86c006c3a11b9067147d852f218d91ffc8c2e115808bb00c7c8649030508bb40eeaa2bb058388bec08c088ae045b83d391e6e89ef0faba361c39a4177541f50a5e466f2337d198c0664069f034ec44e00ae747a7216b013de113846c39f579173852e8297218d918de22cb11732287c7b34245d14bc8ffe461701dd5459022bb0f5c2249d160e05f6033c24d700cc8147d069f86c1944e005b502db03d391e6e9066091221f6113dc2044362508b6023024a09025c3ffc114c0461466f219c1198c0666069f01a601a9c1b0642b2216d82cf414b90e0a870643600361c1afe0dae036a051f431d21efd1eef21f3122f1969051f093e862f0648831b218f9360c8ca602db016d40fb09ed94d8606be01b0e0e460faf9858831b23ff918749eb82c411ee722b1091750f6a245d0a5c8636466f2337d0ce28cc603320333c1a7c0d6f069d81a50249c22810493a22980ae884a202d6814e50c7c8655360d09174297218d91ffc88b61025a2bd90c1409570573a193029cc12e826d873260d800d8706d701b5108e43ff9116e0c2615ef0400448ba118108c284520453140682002245d0b848ffe47ff810a0099c899e4221217b4183e0419020c030d9117e88b60493a25190b58057002bd216140b6a05b845bfa5a593d50389e122e906d088a0461911f89b686bfa36190d8c86c006c3836380e420e4e0717a23782002170908c29c6a0d9407a49106e0b8709891c920c30218d53eaa1f5b41f50fff078381f0843583e5e0800852e42e123ff94432854502a301f08159c8d2f4663035bc249c04f64439063647ff21828192c2b9e0c6c8ffe50da12118200217091ffe21b344bb012f012f6073103a881e101e1c078e078fa1e480f2a147a02972297929ee066110f5287e1143e1e0214bc84d1029402a1d0dec8def43600361c0e2a0dc620f70a5e47ff230b81dbc84ba43010d6f46bb233180cd20cde067b0118508c088a624a90a5e50ef03b7909740b4f0faba361c0db00def03868389c436a82720a5c84b607ff230b81e2e85a210e2841e841980e2e0723041780c6a9f48031a2313c189c078d431484a040f0488ee048725f6d22c619d21b5c86d8436d21b001b0e0d8e0390838b80e50817e0a680a6e0927235bd198c06b403129bc290670f178b8695e787ff886b01d9c0f97419311b30d610da6036d211c8297229791ffca156428b039d80eb20eb603c283e181f2c07ce03e8813d8433284f80f35046142302114897dc14b94308887f025b0864d14dc85760800a06f4697a1a610d328cc603330333c0cc406700677045b108c2890e42291209852f23b9d09740a2742e50b4f0faba361c0db00def038301c341c4e209c4363236381c5e105e0583935c90b482d3c3eae8d87036c037bc0e1a0e2710ac209c8803a1c951c9c872843600361c1b1c0da606c301b6828fa211c0f9105c247ff281bd1a5e94db0d3120ce0f911250200f0400448ba832508c408c60463811900e5a075003ad03ae80eca076903b60201c080c048e048f884fd0902052e47ff213d8f00c29790e9c84ba0513881ed28fa8d7f46c321b001b0e070507270401c1ffc8c2e03b122d190654297918dc8b5e0cd0a19210a74065909e30cc60d3509fa4f3289878200a7ba85c341348417c3ff9185c09de4278a269830a42d18fb941c540e4a0e4640bf048c452f231b90a340a36150f05a20fe3090e5083890f8200a1231091489164c3c9f5c82d10fe690838e6e82d10e8682689e7f82002245d11ac08d723630b5e06270b1e82d1078c82d10ec6871704178fa447d5d35121ebc415d048c452f21b600dcc0dd706f781c340e200e27071d083a141d8093e452b157482462297909280a3e38ef0a5e463727b6516fe8c7e052b87cb42da4245d09188636463723ff90b328b3642dd016e40c52093e4324224fc0c920927431f21844c7c431780b7216621b0c9250412b0d87038302c1ce69410010a5c8ffe427b081a421a220bc102e8823d159c856642a60215c40b414b90a70124e46b7a35d9198c0669066f034bc19ec046142b32229808a444aa34020d8703868389d04e429790c6c8c6e47ff2303c0c14063e4653052713db28648429d016f0189c194a0802848c4a3e881c03792048a4c3c9ce486bfa1b190d800d8e0390838bd02fc3ff94106922e4677a19e5198c0666069781ac01aac666a0e420e2f40431f9a08c1048c4637216b8fa7c1001159c8566420e12448f3022d183b1481d87ff43ff940e899ed4304160488d001001159c95ef0acd0b4f3369040042e122b390acc8a9702a6204f87ff258110c14063647ff2199535b695f3433303078b0fc168820bc7d7a0b84863647ff234bd0d3095e74663019980d520d6f0359030e90c12060a2bab05584099057c45b7863e85579034831b23ff91a7c0d6f031f22dbc0c2215f2170c8dae436c21b001b0e06e10717041782a5289be4263143f8cb4893e82002245d0a5c8ffe47ff8203c0810044902250225808980926039601cc00e740e7a03a201d190e900e9704030101409ec807220bc7d8214bc85b9052b8317865bc14b9135c1f890fd4080550a701bc5249d20091007a80440b4c39fa3f841f8b0e5d0a5e4fe0214503f84072e4fbf2007852f213e0733410050918852e452f231b935121ebc0d0087d5d33681bc906c3824590914893e4f4701b980dd20dd7037901c341c4e0e4e08ac26244095c047904af039bd0e6c8e874543a20bd16fe850c03288148530f2884602100192131a08aee0273232b80c5209c6455707f28287c8531045fa33790ce48cc60334834f80d520d6f06b38558457bc3ff91a3c8d1f4663019900d6006aa035c156287ff27e8c8b6429791cfc9fa54330814503f5a1fb84b98852e8397211093d52066d43a0219980d647dfe170c9d2e45ff017942b647e8c7ff4361c22b084940f9c9ee787ff210d43f1e7e921ffc9123466f219c9198c06690354835bc1ace558a0c141e990c7d0ffe466f219c10ce492a04663019980cd206a9034c0359cb02c49391ade8cc6066f112385a307428a660e7e87ff212c8117e8cde4339233180cd206a906b78359cab1c71ec7ff4401d0e4a8e4e439421b001b0e0d8e06d301b68122c9e9c0e851f7114bd1e9c122d051539910cc606b7924e866f219c10ce48cc60333019a40d520d0706b393fd82e0a74082e04341c242a46163dce24fa0c689f5b0c6b06344faa863582371ce485c3231b918bc063039150d860a3e9a0485c3231b9189e0c4e02eca18b832442dfd0b7405b9049f2192128e80c4e22c50b864717039180c6886354318105f848ba14b90d528d564663019981a4c067908d211f782462297927e81cb146c3837bc0e200e27089c21701129c05b938ef0a3e150f1b1b451f04e2821413c08b100c378390a391d0d8006c5038a9f0682e123ff90d640d7e061ba64390c120bcf0b9d06c0037081be80dfc09bf456b213142aac245d19de0cfb0493a11d02564297918dc9a010543a14800c9087254f5d0e4e888805c186e3841783e0095294e4309be86270f178390a62e8f7e43718f4ec14307b34100514bc8b86463721c851c8e86c003628379c0e2a072506e381921137c89bf429002a1d0a5a84d204d31c8289f38ffe8a3c0c6e84fb84f98246229791ffc8c2e036c0375c1c74093e430a029584efc313816bc2c5e3d9e297a0e4287244360036381afe0dae036b18ab8d861007823b099e8f3e22958a4e42e190bb2905e04d319d983628dc7826d27b14aae425785bbc100109b4921539410ffe4677a7a31198c060928f319c60c6b0dae436c21b001b0e7a7e0800891742e123ff90a8c0a8e03ae018440c3886b04663033bc1a7c092745b7857a85831cc886c382398ef7c1001122e88ef02549bc7852f23ced13dc1ea60dc20721071719ab82462551808dc24fa1ffc867249baa19a4183c0d670c3909ef14bd04004c1aa504c2892134233681e63091505c247ff233bd0cf28cc6033301ac01aac55a6116c2bea13de2a1e096c241e0a5c8524140f05280a1106d406ff9cd78246231b90db00e270727024f924642dfe1b4c8da7436001b081c1c07080587058e86bfa18d50d801c861a9c2cfe0a5c9057451d81ac528c205c24f2e89fa8246211e822c25c320a5c8ffe427b1e5a85df04fe8f221e568e88052e852f226b80cc21e443cab1e273045052e452f2794114dc1d2f30450a5e4e97814b9304485340927235bd198c0756467f01a30130e528e0b848ffe45c381768135c12520e9fa764c3b6c1e0c075f22c180ec093750304830e90d6086b24663019980d000d1e0336819d82ece84810221078603c4c9d2f14bd052e4cda02459091487624e77a23780c521ad9447b83abd2fb68a074523099e8297229790a6c04604457022dc0ea889ef0b4a96ba87ff23098116e13b60a5c85c247ff215843c068a660e9c859fc3bfe1d3a3c00074e443f9d148ee003ff93bdc8ade0304830e90d648666034c02b1d1ffc8c2e055702c1d1d8e87064d8c95dd836a048a83b021d89170c85ae0eee2361c1b0c06d4071703918226a95460e3c0176520bc0c4e031a218b8c864123114bc86d8071382dfd0b6a1dd1082b8469c29e01dc30ea9048c452f21ac10d648cc6033301a681a7c069802b68413c158e87544557027bc1d8e9bc9241505c247ff22efc177405de061d21ac50cc8068d04ff07568246210d439f286b24333019d80d301d0f03a72223c28fa8ebe46bfa3619159c856643600361c152c0a9706d30383c0e2406d803b121d810b5c0b7f455703b1d0b74093e4237016310b2a12220a5c8ffe465d032ec0a6405340537014e0249c9cbb46b7a1ae10d748481066301990199e066c0337033781a5e0681068f834fc0d50069c0ebaa10d4111e103a1d7d0a5e4eb48110808c088ae045b83a990ea8899e027c05a540a043abe0ac21d420563a758d1b0e1cd9226b0ffe461701b600e0c0e270727039583ab48ade160f048c452f231b91ffe076042b681d89155c05ae0e7103b1d0b700b7f4e3c26be0209e05b902dd01d510c90893e44f78313832106eea0b8485de373b06292d3f1d200e8aa361c1b8c0e2e07231d3185df82ee80bbc0c3a4358a19900d1a09ff0ead0a5e4cd5a13e075341005170c8d8606e3037fc1c5c05d94a1622fe815ae855e02fa020bd0848137a080284350e8c83af9111c04440e8b882f8e8a251f51b0c8d870e690762829721d393a1e9d0c45371cbb8297212110a6c121a1ffc8674433b233b9198c0666066781aa40d6406993335048c4e518c6e84479cc885c3272d90d8c986046c7018c49b343ff90c388c3a482b818240ec08b06075f258340c22416a0802848c4c3f0616130c00d870245224590db0046e046f024f908f220be170c8d7f436321b001b1c072107178176535288624373b055e105f1cb6048b2122908dc7196392418d609188c6e436c0389c1c9c113842e022d7816be7286396c048c4a0804fd03962891642452361c0db00e27089c21701094a095e127d052e429c049391ade91bb299b1cb3080305c042d8920a844381118417c38b81c8c726a0bb2848c463721c551c5c86c006c381c480db00e4e089c217010b6205b0089c893e84cb0816862b85ce826081308102c84cc0b9d0b864e49061610c6a8ad742b622f98178e176626822e1a08008438043d081685c3231b90c620c5f02eca1898324414b9096c527a08028b86426a0269c31c217662a94115846c381b50122c955a2a690c3a430e21828cb644130200c6f6c543c55d05bfc1ee938e01002095024fa109e04280a0b14d113f70b8646e3038b829029b07296904004c1aa504c132c4dbe0aac164a0802848c446f05518105e893e4433836b90ad486c002c494c98637216d0a37c1828326c123114bc8c6e4e21a6fe037aa093e46d7236bd0db486c00361036380dec0712070f81ca0150e8a570ded9458824622e1918dc8ffe46170707912bc04ae0256870a537c20b7f4389238990d8006c2037281ba81c6e06f10271027790a4284f142f9031f830a42979170c8c6e47ff230b8150e9929437b231f80d8006e529cb04014246229791ffc8c2e049f236b91b5e86d9436001b080d8a06e1037b0385c0e2406cc0368837580de80e1f038e0373809c41bfe0543a14a014ae0480421806571360e185214bc8c6e429d06f4c3636924316ff0c6e4df8a551937d08d87032881bc8290c1231127c8dae46d7a1b000d8406f003890387cdf2c123112bc167d2a8d0c6e4290a31f816bc49e618dc86510de9a14850e1c8d8e1bcd187f18dd04e60a430a560aba02a1d37a62dfe32528b5e3273186d18dd0b8645cf017840ac02b5a34a01766080299a14272a108422b4123109286c8608c095df117f0d6f46630337845fc10010b84863644bb825ec1e0e07804dcf09fb85c3231b935280c6742eca6db421f41aed0a640648848b2369d0da886c206c3836d81c4e1474129f10d125250b6e0557057a8200217090978097b03c021e090a049a2e13f514890c7d076803ab252cd2912416a160c1b86438aa1c591c5c8e2f436001b081b0e0d8e06d301bd81c2e0712070f81b600d8c09164c47048a852f26d7d1b4c8da7436a21b550dac987e436001b081b0e06c506c7038780e4a0db606fb037bc1c4e0700039206db4150e9b3842369b6782462297918dc894e0290048e05bfc123118dc84a5025202dfd31828caf0d7e18e3824622e19122c848a42368129408dc04a40d160176517ee1b4d436001be80dfc072102aa8668831a4100518dc8d7f06d7038783122082f44330219c367e0b7f45bba1964195e67561c4c8e2743610361c1bec0dff02aa8ad68200a2979170c8c6e429d019600c9099a402eca6a5117cc0bf706270327815ac99a5129f05c24d67a60d5282604cc04db213082e741231359684a4336b0ffe4353256086a7455b0200c4b243d6c1c150e0c86c006c3835fc1b5c06d40c488916831b23ff90c7c91d42917122e117f07254c29a1b0008f80da6091509a62053040042e1218d91ffc8546054701f080fb80fbe0a63057a85c3218c033ca1aef0bb307154717238bd0d800d8706c7036980db006c6315706260d120c67852f231b90da898a046c3819608a541fc80f9007f003a1050703d5420f90cd48cd646630199019de0cdf34f505c249bf8ffe8200a20bd308667f2122e8cef06a38249d16dc2c9a1afe98ee0d8304004a0982059098226da33ec8a5e4d4f211b4122c8da646d3a1b510dac86c003610361c1b1c0e1e038a81c941b6c072a06f781c181c4e07240543a656135528c6e463f068550c5c18c14c3f016c41ffc8c2e160f0b864637219210b641aa30d5085d98313043e83294638d0c60187e24e30c6e4d1606a6118fc1a154317194e8d20a69e5350685b235271131170d1a8b423e044340bf81a5045bfa1b140e222dde0802882f46bfa1b190d800d8e037081c84cfbc31b933a08648423701c952d2e245a0a5c850d050f07b0891704618200a31b909148da6436a21b590d800d8706c7035fc1c1c070a070f01c941c4e07240417a19210b640b7f45bba18c034c08c6746270586831802af859b429790bf81a50436281b540df00e47048b21229150e863442348283834961e0a080286c406e3820bd09aa26fa0a5c8e47031a218d50c52062403c025f6d0a181a2d1a3d0b8642eca67150e2a87164717238bd0b6406c003610361c1b1c0da603890387c0db006c6048b263e42454458c346451744ff42e19173c1a150ce2a18980b641a240c840c678cf2843e80ca492780394a1ca91cac86c003610361c1b5c0e3f06d3863a433ce245a09188a5e4637231f832288658065782a1d1bde86f946c3836380da80714048b212945bfc361c1b8c0e2e33d50a87437b237bd0d800d87038a99eb86bfa1b190d800d8e0370838bccd5c3ffc336a846e1fbf18f7137d06820348157d848ba19c00cf264f20c6c99e91ffd0dc6072319ab8332a57a4af9c12293122319a08028721439221b001b1c0d7f071f81b58105e848a423e023dc633418d11c8e86c506e389be85fb818d10bea87214360071885c3231b90c9099c54392a3939173c06c006c3838eca1a436383924100518dc86484392a1c991c9c86c003610361c1b4c072006c3040882eb0848a4bd98c66848b236990daa86d6436001b141b1c071506e381c90170c905e0b43818d1137c8be70bb304220aab062605fd863585f30ad685c3231b91ffc8c2e04e7213910ca0507a2c0a30ea09188b8647ff230b80b6404a60cc8a50782724123114bc8c6e42d9012980c9089ce452b89c682a8082f85b30b1e848ba18d91ffc996c030e21ac1198c0cef06b7835ec124e990e0c7d0a5e431b23ff91bde0e270c60a2a1d16fe86490291016d432d8061c4c7a8478c358418d92bb83ffa17fc483218dc8e270727044e45bfc31b91b4c0e17038901c84122c8b7f4ca80c67864f05b48200a23dc10cc04f00a5b0c6e46d321b5120cc86c006c3832d80e4a51de193c058a0b69048c4ca0a361c318284a505af824591b4e86d64361036380e3c072429c506d4071f03918122c98ea18cf09274917022d845fc123114bc992f46c381b50091484ae04af02a1d28662dfe09188a5e46f78389c150e84b016ff048c452f2450c32308d87036a05518091484ae0543a37b90df286c206c701c300e2805b416ff0a5e4637237bc1c9c5256091897584c500361c122c84a53183052e452718f88637219210e4a98ee0e4d048c4390a39190e4886c006c3836381afe0dae070f0389c0dac0916424521294312249e616de195a0802886609010ffe430e2195924941ac20b74059a45878b7f836001b080e240e1f24f3046e0c5109164245212313124408a0cc2297a0b4a3f7e18dc8c7e2511098e105f0c6e436c037bc1c9c18d60c91040142462211808da11612903048c452f211e80a54093e42520a878c5c26334314e122a0802848c4433011e4127c84a50252063051b0e0dc60717041784df4297918dc8def071383938150e914416ff06c0038a905e8200a2e19308606344633a17840bf8105e4c4c81c55105e86c0071d98a8848b26244245417f031a42378314436990dac86c006c701c540e48105e0c690b8646d321b590d800d8e038a81c90baac2e191afe86c64360036380e420e2f2eab047a308904014246211f0c234100509188a5e463726189160c18790417a11e408f8093e42528129016fe8a87465b0b77836b261b11b1c0bf70392063482462297918dc891642452237808da093e425702578150e8b7f432885b485c3236990dac86c006c701c540e4805d945fd8634822c8afa824625040bd942e191afe86c64360036380e420e2f09a08634872305d6117ee18d20a5c8a4609db0401424621c951c9c872843600361c1b1c0da606c301b68122c848a4417a23d808da24fa080287214723a1c910d8006c506c7035fc0e2a0dc7036b020bd2a528846122d141309b5045915ef182c091908de02a881314122c842548f50da786bfa36190d800d8706d301b60122c848a4237023d849f41001122e8fff04630231c08c80465024881d400eca0ece43b481db0100e048e048f85ca81d7c980e0a7b980d82d08762852f219840b848ffe4ba4018710d6086b14359233180cc8066603420343c1a3c0d3e06a38353c0d5206ac035b035bc1af606bc033b017390bcc17af0bb3a17090c6c8fff0be903b1d2fa2063e42dc019242fb40eaf4beda13200bda04cd057d21d51115c0bff0bbaa44bc4df45a78297431b90c64164c4bac215581b0e169c47271241855b85928246214b914bc85c24bdba15580bda17bc032b214880a480eaf431905a712eb085ba06c381b601bde0e2707271769831b216d40caa169c02830eaf8297259301d5e85242cad047c105f0916489c212948ac417090c6c862905eb85d9d2f4a175f0bb1818f90c925dfa0c6c8b0603b025e6918ac0ca7031502be9116e04e10b610ea68246229790c6c8c6e47ff218f90c92060a0bbf2315c0b228eaf42da85d611b0e0def03868389c1c9c0b7f4324216b00a540a87428e025380c9a96ec0b690fff0763a16e015f488ae045b81d512eea8d872eb1048c452f231b90db00dba06f78389c1c9c0648452b816e422220a874a3a093e829721d39096c167e299b059142da85d612274170218dc8ca60bac2361c1c9c11384919115885c3238b81c8c05d9431a21784633c1b0038ac16b8153c05c14389238990d8006c203810381c8dbc3ff92e600c3a4b9f817091ffc93e6431b257a87ff42e191ffc860a03b022c180ec485ae054f04fd02270856c4a160361c17f6484a096c22fe0b848ffe4358233180d524f9a10ce20be14bc85c247ff219842e0605ce4354a3559198c06660337033780d180695069781ac00d720c3a430e214b90c6c8ffe4b88a14d8235a58a60c6c91ad031f2325cb8241844b1042e191b8c0e2e072305a1c20bc05d94318863483251623852f214501ffc967c061d21ac10d6286b24663019900ccc0d1e069f0351c0d5806b606b7833fc0d1a06b5035e019d8183e5baa2da0062418cf052e431b25a21169e0aaf0908a1d892d860ec742c8a59500b24969602da818f90c520eaf43ab228ec2da00c6743120313c0c9a85ac08868b7f824621c851c8c872443600361c1b1c0dae071381b5816fe848a45af9231858f96bf8757a18b5194c59020a5c84400b5725ae42c9816551d5f052e431b21d590a180eaf4316a329c15f488ae045b85a543aa417090c6c96a30b50217b00a0407564316a31bc0c4a098713fd052e452f844383ab45930140e3abe0a0c85300a090632047d02cdd0914870a43600da6862b8592852f214a009a2102846c381b981bae0def04ef22a1d09c48a3e080c11908b41074e85c3254a520bc05e40c6b05a20ec5052e443f812d8242414b9143e1d5a22742dfe0c6c8ffe4b19851202bce061c435821ac5198c0664068f01a681a7c0d470356035bc19fe068d035a818f92ca80ec742d00596c0e9c8aaf0297215990882062504c381d59143e27fa0a5c96520757a149018ac0a074286075682ac818a82c9418d9155e0ac74b262329c219615ea0bdc8592026403b1d0c6408fa0245236990d8006ec0377027d8285429790b84863642f6018a80ca809d60763a1d5111f4052802452457ca4e43ff90c140ffe4a240579c0c3886b1433201a580a9c588a0c7c860a045381538117e8579158f04fe0ead0aaf158f05b80af5060a0c7d06b90c7d0c36435821ac91ace8cc60333019a40cc40cef034c019c821a20ace4200248b828a8841c08c30ffe46b7a1ae5198c0666069781ac01aac15d80c390ffe433121995198c0666035804f6c61d41ae41aae55861a5e86984af3a33180ccc06a906b781ac8ab0c3ff90cc495ee0ccb0aaf0b9d054d24890cc6033301ac00d7257821aac8666035c94c687ff234bd0d308cc60333035bc0d64124e0c390418102d06110cad115f09150c1f030895d985b709278abe063e82e122b3925b0159a0b9c8c1e0c7d0400448ba14b90b84863647ff212d810fe158a0a2a030e90c3895b10ace233180cc406910354835bc25d888164246856d1177411c202e721599183c0698431f2293ca30410012302842a233505c24ad382b390acc8bba02f5047082b249386066311c68697a1a610d328cc603330333c0cc412ec4338033b827c21186122e866e066f019d01a5e04614487a2b3909400ae6114f040042e1219880d52081642e7211d81774466a23960ace4697a1a61198c06660976219c0835433180ccc06a906b781ac8ab142678282c17091ffc8d6f435ca33180ccc06b006ab115b824622e191ffc8c2e05bb0257c293804e2292704f144efa10c445dc1739183c1872080286ce0370840ac239449380c3885c2431b23ff90c22511a144e297a132e173a10cc20be09189546049f236b90db486c006c701c480e5005c142e0253d0637416b8154e1632170c953f18dd048c4390a54f48acc32bc633410051b0c06d402452245908f24126114c11860c42062218cf048c472321c911b0e0d8e071381b580b80895e0915040148ac2361c1b3e06d406e3038b8122c8472442315298a77063e882f09bf8200a12310d9206ce06d30373c0e2407210245224590b8285c044af050a0127c8daf436c21b081b0e07200a8581399108c04724417a40880b14047c06330c678200a108008e485ae08ad048c452f228f829fa09ce437421b081b4e0e260815091682462251c094c091642e0a44e836a4145052f443d92398505616bc058a0324232bc633c2ab829da51b60c1430ea252a2b1e09aa20be1b0c0dc604df226fd09a451da0ccc1a1a09c406ea071b949383140c6786c38371894cc297918dc8528062f94988663019980d5206b2061d218710c124f9a0b443f1a1ddc85a10ef104fe441d098787d7216847d3c52ac3a7416843a142a780b5c2bbe0e24170614bc8520293b06110c7d052e431b23ff91a1e0d6f031f218480a4c13b2122e852e48d2014e5148c0525027d0249d11ac13fa098c17660800891744630119027f4245d0c6c851809f504e0291d0400448ba2318118e12161a0e26da0b8085c142dd134e82002245d118c046413f5110f1b5d119d121d05b20ca50a5e4637237bc1c9c147e150f06ed06ef94908324214b0543c13c513bc85f20c2909f60a1306940a7306364687835bca2e435bd2398187228ba35be198c0664069301a48149e14e6198c0cde08c10b8646e3038b8907c28fc32441005088a0886105f131c14bd06b018750e4e091911388262882f84a70a8782462297918dc894e0290049045bfc11b4417c18d91ffc8aae0563a34bd0d308cc60333035bc0d64063e4308861c8332068d83330325c1a4e14e6198c1a320c7c852e47ff2184887bc192116bc2dfe0d302b3a0f904a96080086b043592359d198c066603348198819de069803391439842b0460860f8ffe84c38500831f2415c9f3422dc45fc2bf87ff411e4117412c609a2277e134c1766091888e6025681415099013ca102c90d109170159910ae11820c5044d60e288d8e0df30b8642b6250b00bc017660b021f56170c856a45ef856c85a30fae8246235fd1b0c86c006c3836980e2406d8048b24d782e0c2f18306c4bfc52f445f07ff43ff90b044b120d841b8a0800843e26cb04f9140d0684068790ca8200221b810ee205a1b4c86d4436b21b001b0e0d8e038a81c941c4e0724268d12a6102d0400466f219c1198c066603310341c9a4c4ad48bd417091ffc933004db24a810c3884da45dd82f582e741bf91bfe870043600361c0d8a071503928389c1c8e4d1a0a5c84740523850282c10fa7860f85ce85db864d82e124edd0bd24eca08008917483501280102c8476120f06b9249d078945ff93d686c7038bc82f41005170c84be04bf01e2509bc85a60370a37191b8e86c006c381b140e4a0e27089c2391c9aec17091ffc8bb606130c3785db0c3782e1217a44cf433790ce28cc60667835bc0d28124e0a730400440b22679198e86640d03040042e123ff9102c86624663a1995198c0664033301ac00d0206b904cf2493817ac18720f5a89ee0f43093f127d05c247ff219890cca86684663019980cd20d06035801ae41aae09b6492701739177630ea080086a946aba33180cd20cde03340118508a4205a080085c247ff24dd408c28452040b219890cca86684663019980cd206b0035c8355c249c456e0b848ffe466f24a81198c060922f7081644db220dc230c2e190d8c935c46c702fec17ee0e2f0bb3043a102d06624663066c82e1218d9187c0620140d04a5127d123c0b810d7f46c3247a50d800d87039083938247844e20cc486654663019980ce806792365093e42dc9232868304da86630d26899f8400840b2265826d42ce83f742e190b4c05c142e0248f117ee0bfb0bb30662091188168677a19e5198c066606830199409b4840042e121328218605ce490a881682e123ff917de499e080085c247ff210e010f4081648f6219a117de05f903348355c2e7417090c6c8ffe43008180861bc13e077dc1001122e852e42e1215140a8c0a8f039e01d700f84077547d3a1f61096c087f02b2234bd0d308cc60333033bc1a8e06700493a118108ea09560b2309ef0f5104f81e7506640cf1067448b792b5822c88168200214b9096c12ec4663033781a5e116c4230a2b390acc8857020e022d8873c245d0b848ffe4331033bc0d520d6f0493a493825ac8670433924a810ccc0669034c0359c159c8566430e22ee80bd4173a0800891748b621185115e04a9040b21070106c0ace48c98484829724b007ff43ff922041107061b24760856c1cb80e9c117a494892b5866f219c10ce48cc60333019a42410067606b38243914dc30de0b848ffe42fc02fb82e7410010b848ffe425e025e81dfc8c26045b8275d08c092821a1f08af124f076203a1045e83d543ff9184c1e961ffc8cde4339233180cd20d6f06b392518200a2e19097c097e09b9124e48d78d2f86630cef845b04608354a35591aae8cc60333019a419bc0679033410ad82d91279827c0a5e827c079c8583a361c38344730677c331866f42e1918dc8c5f0318819210bb28e4e46c38e2e85bb8b7f8637235fd1b0c86c006c381ca41c9c48021ffc8c2e04a7a1150583c1b481bbe05084284a18c847f4490889c417e42e7417f009a806344390a1b000da006ee249f0400448ba198819ae0cef040b2249d11ce043802ae0117042f422d8493c47882bac2bfc7ff4493861d4361c727423f850b414b90c6c8ffe465d10b286630d7b8557011d40acc9193121d04d113bd0558102d065916ef0d871bff05b90c910ffe457f02ab8246e187218dc8635431a23278195e19220d608cc6034d034f80ada2bde0b64192208f424fa169c0b461f8d09174297212d412ce249e1ffc8f8e03f121608856c36990d801bba20cc122a080085c2431b2343c0d5205ce48588301c237413b20b84863647ff218040c04186a130c26da0afc3e3a16be24fa1c5c17661ffc915e187509bf48c402ff82ecc2fe82ecc17010b7424fa0854205a122e852e46778343c0d5209274858814948d7419483244245d0a5c8d6f46bb233180cd20d26067b0249d0a4a14e6122e86b246b3a19980cd2067603390243d0940118608009107102d06c21b1f0d7f46c321b001b0e07120727106088d7863e8230a34ed0cc8337e1ffc8c26045b82bfc08c0857c48240cde88c48d6787ff22b3922ba30ea0c6c8ffe4309042c5222618fa1a1e06a9085884ec866306b08200220ec0838090f48b30461834a854e82500927841b08a786c38709820021709156c042d02e7224390d528cc60ce9085613ad0cc6034204e082b70aef8523099f827484da88d48d0f8663066288d2090e840b2239c493c33186b7c12a4276418447ff418f90cd235da0cc81ae2198c06b007ff2309815fc1872122e852e425a02598493c10010872087b102d0400421b021d840b414b91ffc84b602c1021fc121c8ace46772333c34cc45b43594137113bc89c709c5052e427b0ffe86b3a11810cd219ca170c89bf42f804dc8200219941a0e10c3102d0ffe42c1021fc22d89165159d058222f506a90b9d10920851842b519bc86724663019a40d520d6f06b390ea82e723318354c149831f4199833b414b91ffc84b6043f816082304118122c819da0d3086660ce10cc61a3d060c0ca50d87036c093e86c386d482b321ac90ccc1a620b9c860918751035127d048c452f231b90db00def0713839382270893e42e0212c016ec0a874328864886f78a8788a38a87868790c4852b864882e0a447c2bc432d83244123114bc8c6e45bb012c00c908a874392a1b0037b4361c713c2dd83244389c1c9c10070b830b864717039180bb28c6745ef063586c38dc6848ba14b90a7284aa120f0400448ba14b9102c8927442b8259c23041001122e844a044b08be88610e07848ba18d90c7c8d6f46bb233180cd20d5f067b03059114c249e1aac86660d7310e914bd07254360071284c389fa8200a1c49208e86c0044301114860417090c6c8ffe4331243f4851c17090c6c8ffe4677a4249198c06010301101c85c3217800bc418d60a4c275a0a5c8ffe48298187121728532035c21ae90cc80ccf03440343881b4414c85fc23d80a5812c608009005122f052e42e1218d91ffc8cde4339233180cd20684068781aa41ade0d6708298431c219285cd031e0433d0a64419e0800886f206f04e0045b83ff9184c13b215be15b609c0403e1ffc8c2621730400440783a5885fc13802764132426d41b0871341b001afe20be0b848636485ca1808216290570c7d052e42e1218d91ffc8c36430e21804197618fa0b84863647ff2180884041001122e852e484b0205908b0086f0230241b4096a249e0a5c85c2431b23ff90cc486654334233180ccc0669035801ae41aae4216122e843c0835041b4493c14b90b84863647ff233bd0cf28cf64663019980cd206b006ab035d820a6063e465d8415c0c3886100b9d091747ff83e5c493c22dc230441784dd4123114bc896f025c893e86d721b610d800d870390838b820bc18d6122e905b0c6d052e44b381168230414b9096a045108c30c260c390da6436a21b001b0e072507138401c2e04313c2ecc2e190bfc05fc0bb30c7a124f0917431b2124831f414b91ffc8cbb03040c3a829723ff9197406120c390ffe4613022dc2be41229122c847c046f082f86630d3e85c321c491c4e86c006c3835fc0e2a06d406e301765122c85fc081809be856721185152e229e0878205a09c0275a0d8036ba0b9c881646aba19a433441005170c84d502f8020bd108c26fe094a170617f426fa080286d406e304089122c884609b9040146c301b50105e88f7091506c01aff06b0186d052e451d8143029cc12310dc28dc7436001b141b5c06d5049f211e8245414b91ffc84f409d5052e429303ff90c2413b6134e20be14bc900418dd1002102d0cbe033006488332a19980cf2249e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20632 24727 == neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20632 24727 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124)) (b8 : f 8 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 79, 84, 90, 120, 144, 169, 180, 206, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b60 b72 b84 b90 b103 b124
