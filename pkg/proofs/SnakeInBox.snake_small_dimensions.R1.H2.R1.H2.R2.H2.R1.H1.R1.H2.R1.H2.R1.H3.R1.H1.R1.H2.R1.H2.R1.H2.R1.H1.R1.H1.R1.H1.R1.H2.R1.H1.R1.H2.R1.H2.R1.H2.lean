import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))) (.fork (.fork (leaf 43432789811215) (leaf 113810124955783)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 26939175854089)) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1450033) (.fork (leaf 35737416605713) (leaf 35737416572945)))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 103915996995749) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362543153) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042054213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 98531217785703672605851654)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 120410416455883) (leaf 113813212455051)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 130306960629957))) (.fork (.fork (leaf 121509793800333) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (leaf 44535523123217))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 64327135158341) (leaf 64327672045637)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 65426780905495)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930377) (leaf 142662397276985583665217688)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (leaf 149916247450678124873580752)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8255332443)) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358772929) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4227353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4309353))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4260207) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4407683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407731)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4407751))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4440541) (leaf 4407775))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 4522495)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14362001419) (leaf 14362435670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 12214558774) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 14362001467) (leaf 14362828886))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (.fork (leaf 15772336214) (leaf 131955757547606)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 16107921520)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (leaf 131956428636256))) (.fork (.fork (leaf 15033327712) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7185ad8ddc617962771860d8edc62e362b7184468cdc619ea237184e18f5c6120a2d7184d18d5c640e225719a388e5c62fca29719b388c5c61a82217186c88f9c614aa2e7184d085e226ce31e8d1338cc9c474e309cd1538c27f43f6932718582889c616523c718f748b1c65c221eac9a38c7a3448e30c551c38c5e5450e30d911838c5db41b4920718f468fec61aba2fb1840a8dec6139a27b18bb685e527763091b15d8c316c6763088d11d8c5f747b631fdd16d8c20546b63091d12d8ca20473630c9b14d8c282c6363096b10d8c2fac7d630c551758c5e546d630d9106d249ac610163ab185058aac618b632b1864d88ac651021fdc9e58cbcc4596309db1a58c2f6c4963080b1c58c242c51630c5b1858c2a6c41631fdd1f98c2b9c51012f318ba38dcc615ce27319e988ecc610162b318b758ccc618b6233198e887f727a631fb11698c2c146a630a4b1298c226c72630e091498ca204626308491098c2bd47c631fdd1718c22346c63095b1318c342c2e353a318b448a8c675223231848e888c62d3a3c3185738b0c62f0634318fff890c67b223831867b8a0c65ba230318b75880c63dd63fd184058bf46141637d1844d89f4613b63bd1852d8af46510233d18bee88f462ede3dd19dc88f3425ba32a511ae8cc7444ba30bdb1ce8c242c53a30a9b19284c7463f6221d191a88fb4679a22ed194408db46113626d1854d8eb4610162ad184858cb46123622d184a58ad0279a30c011668c7ec469a30b051268c7a3471a30dc51468c2f1461a31fc71068c5e547ea33c5117a8c37ac6ea30e0913a8c202c76a3084915a8c2bd466a3091b044648d4618023d518f468b5462f0635518486895463fea395184e18a5462eba31518bee8854618b63e5184058b94611363651944089946138a3a5185e282c5254a31fff04fb4c9462dee28809128cae442f293c518bc18b146149634518725891461a96385184058a146141630518b858814618b63f9185f58be463fb637918bee89e462f2a3b918bae8ae463fea09c299c8c212447230af504464f64618022d918fd88d646148225918ff08e6461822299185c08c64651022191864d8fa4614162e9184b58da4617d6269186d28215275231fb11548c7f7465230c5b1148c296c79230e5b1648c256c6923080b1248c282c7123090b1448c342c61231ff31048c292c7e2309ab1788c37ac6e23089b1388c366c762309db1588c7bac66230c3b1188c5a2c7a230bcb1688c306c6a231fab1288c5c6c72230ae71488cf84462230c091088ce04469413e11867b8d0425c230bb91e084d8461802261185828e84617d22a1184628c846198222118b868325278230b051608c26e41cf934119a50890462f6a23e09c08c300450231fb11808c7ffc402317e11ff0c7f845fc30c111bf0c27ec4fc339411df0c215457c3090d19f0c35942e2923e186008f7863f622de18f468d7862f0625e18fff8e78675c229e184e28c7861b8a21e185e28fb863f8e2ee18bb78db862f2a26e194e08382275c31fb11570c2c1465c317831170c7ffc79c339611670c5d1c69c309f71270c2c3c71c30e091470c2bd461c30ab91070c21247ec3088d17b0c7fd46ec309c313b0c5d7476c317f915b0c348c66c32bc111b0c34147ac3226116b0c26e4118935618f58895861cc61fe29cb0c7ec452c336c110b04c5861746094290b0c7ec47cc30b051730c38246cc308491330caa8474c30e391530c7ae464c309b91130c5a3478c31fff1630c339c68c309f71230c2c3c70c30bf71430c7ddc60c317771030c2bd47f430d3117d0c20146f430afd13d0c26f477431fd115d0c223467431eb111d0c37d47b431fe316d0c384c6b430e6312d0c2b8c7343089314d0c7a4c63430cd310d0c2bcc7d4309891750c2f646d4309031350c5a4475431fad04d44aa86180232a18f7488a861bd23ca18b608b2863ec20d409a50c7ec449430b051c50c5e0c51431fff1850c9b04414316f71f90c5eec5e4317471b90c7bdc4e4309f71d90c3824564308491990c2bd446432d411e90c7fd45a430bf71a90c270c4a4317f91c90c5d7452430d231890ce884424336211f10c93045c4317030fda4d886160a262185dc87ed274430b051510c2aa464432bc11110c341478431f771610c2314684308051210c7cc470430e391410c2ee460430b0f1010c2d847f830db117e0c2bf46f831fe313e0c2f6477830e6306694af06180233c18f4688f062f523dc185d48b706139a35c186a089706195a39c18b888325253830af518e0c7fd443830b151f60c5d7413852ec18bde87ed26d830af11f2049b0618023ac18f468ab0610a232c185a488b062e923cc184c08b3063f0234c18570827a249830c011c60c7a3451831ee91860c37a441830aad1fa0c5b045e8309cd1ba0c35044e8309a506764ed0619ea09c295a0cb5045c813341871488d062d5a3d418648832525a830b051aa0c21244a83324104464e506180229418fd88c5063fc221418608831527c831fb11720c5d1c1c1136418fd8899063ffe3a4184fd8a9061c4e0e089920c7ffc44830af504fb4f1063f622c4185978d10617f62441869383822708317831420c5b7460830cf704e1481064f023f8186eb8be062ece378192c082f5a4f031e8d1dc0c5a7457031f1d19c0c245c47030d6f04e64f60641022d8198c08d6065102083c92c0c7a347303171d14c0c387413993181844d8860615363e8184058ba0612163681848d89a0612963a8185ed8cc0255030a351940c24d4450317230bfa4f20611e22c8186408d2061a2624818bb182d8a710308fd05264a2063d1a3081848e8f00241030c5b1f80c256c5e03080b1b80c342c4e030a4b1d80c276c5603171b1980c7ec4460317831e80c32345a030a8d1a80c33d44a030af51c80c270c52030c0d07044c4063d1a21018ff98f80616162e0184058d8062e162601862d8e8062d362a01841e8c8062fba220186368f0063e3a09cc9600c2004680317b11200c298c700309131400c320460030bcf1000c5bbc11e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b123cc7f6c70f3088d143cc270c60f30a45135c481e63f623fb9844d8bee6153637b9840589ee612163bb9848d8aee61296363899dcc7cb41b0523b986008f6e61b422db98550829526b731e8d12dcc2144737308ed111c4a6e6124a31b98f56886e61a2a08209f5cc5f9419c92eb98692832526d730bff070749ae678721e8c9d5cc2d842f3d2ab984de8cae63fa222b985d88f2e63fc62cb984098d2e61cc624b986b18e2e63e6628b986598c2e615aa17d4905cc2e0c7e730a63179cc2d8c6e730e63139cc5d8c76731773159cc27cc66730903119cc32f412853d398418833625a730c2904be4d4e62e620db0929cc7ec472730deb149cc2fac6273080b109cc282c7c73091b171cc392c6c733aa90704498e618023a39981c8a8e615123239856085ba244730b91052a4f0e6125a2c3986968348a6873172d121cc29b41399383997ec8a0e62d820d40981cc3004407317111fecc2f0415112fd986008df662e4227d986508295277b30c0115ecc2384594133d9852588f6612963dd984058b766121635d984e5897661c162aa09cecc300453b31fb118ecc2c1443b317831f6cc21445db338691b6cceaa44db334691d6cce50455b33ce9196ccf86445b31fdd1e6cc316c59b30e5b1a6cc202c49b3090b1c6cc362c51b30a4b186cc22ac41b30e6b1facc226c5eb31f5b1bacc276c4eb30e3b1dacc5a2c56b30bcb19acc5dac46b316db1eaccde645ab31f0d1aacc32344ab309751cacc33d452b3084518acc251442b30e091f2cc270c5cb309a31b2cc37a44cb31ee91d2cc5b4454b31ed1192cc7a0444b317811e2cc5f6458b30ae11a2cca16448b308e51c2cc5f942f2928598f468c1662eda205984e68fe663ffa2f9985568360a6f330c0113ccc7ec477330b0515ccc7a346733178311ccc21447b333f1916ccc22346b33097512ccc33d473330e0914ccc270c63331e8110ccc5e047d330b91174cc29546d333c99134cc36947533176d154cccc64653309a3114cc5e141bd13c9985828b2662f6a34998552892662eca389986f48a2663d7230998bc2882663ffa09a29f8cc30045e330b051b8cc25144e330de91d8cc7ba4563316c1198cc300446331fb11e8cc21445a3326e91a8cc27944a330e091c8cc5e0452330b91188cc2b8442331765052a4f866123a2e19854e8d86651022619844d8e86619362a19854d8c8661016221985058f06612162c19862d8d0661716241986558e06611b62819849d8c0661296201985ed8ffa62fba2fe98bae8dfa677d227e995f48223277d3081513744afa6180233e98fd888fa6160a3de98bc18b7a6108a35e984a2897a64dd239e984f28a7a61c1231e984e1887a62da23ee98f688bba6134636e98bec87ff24dd30c011d74c214455d317951974c315445d316a105c84f3a618022ce98fd88d3a63d1a24e98bc18e3a6155228e99bd48c3a612ea20e985ba8fda6154e2f698bca8dda618aa27698b508eda611da2b699eb48cda654d21fdc91b4c2d843d3d3d6986008b5a63d1a3569862d895a614b6396984058a5a6141631698ff9885a611363e698f758b9a61a82366984e6899a61aba3a69849282c5254d308511934ca20444d30c9b1e34c282c58d30b8b05c84d1a61bd62469935882faa70d3091b1434c5c6c60d3080b1034c342c7f53089b17d4c256c456137a98fd889ea645523ba98b4e8aea6510233a9844d88ea619363da9854d8b6a6101635a98505896a6121639a9848d8a6a6171631a984b5886a617d63ea984a58baa6755236a99554838224d530ae305794eaa667220b049554c300465531781121448aa618023ca98fd88b2a63fba34a9862d892a614b638a9872d8a2a612b630a98405882a614163f2984858bca61a16372986c589ca62d963b2987358aca61bd63329844d88ca613b63d29871d8b4a67a62352984c5894a62e5639298f558a4a63dd6312984cd884a616b63e2985e58b8a62ed636298fd5898a62e363a2985688a8a63da232298653888a63d023c298bc08b0a615e2342993e4890a63d1a382984288a0a617223029852a880a611da0da49fe4c204c5f930e591be4c358c3ea527c985828ef263d1a2bc98bc18cf262ffe23c990a48f726191a2dc98f868d726108a25c985228e726128a29c9867a8c726138621c985918fb2613462ec985be8db263eda26c990388eb26139a2ac985128cb2611ca22c98b728f326164a2cc98bd08d3262ed224c98b938e3263d5a28c98fac8c326116a20c9873e8fd26118e2f4986fe8dd263fa227498b9c8ed26158e2b4985d88cd262e6223498ff18f5261cc62d4986698d5262d66254985d98e52617b22949869a8c526100a17f490a4c2c147c931e8d1724c5e0c6c9308511324c2e4474930a551524c2a94649317651124c3594789309cd1624c31a468930d5d1224c7ae470930be91424c38a460930d291024c32447f130c9517c4c5c346f130cf513c4c270c77131ff915c4c3814118933898fd888e262dee3d8991f88b6262d3a35898bda896263fba3989862d8a6261cb6318984ad8862610163e8984858ba261a1636898ff989a2614963a898fad8aa2613b63289871d88a2617963c898b8d8b22615ce34899c44892266d823d309c44c7ec451130b051844c5a34411317831f84c27c45e131f891b84caa844e13088d1d84c303c5613090f1984c2bdc46130ce71e84c2c3c5a130bf71a84c38e44a131eb91c84c26e4521317851884c5dd442130cf51f04c7ddc5c1317771b04c270c4c1317311d04c2bf4541309bd1904c7f44441309a31e04c7ac458131ffd1a04c7f8c481308131c04c384c501309ad1804c398c40130d631ff8c2b8c5fe317b31bf8c32cc4fe30af31df8c293457e3083519f8c7f34120523f186008f7c63f622df185828d7c62f0625f19e588e7c613e229f18fc48c7c615ce21f19dd88fbc610162ef18ff98dbc62e9626f187358ebc61bd62af1844d8cbc613b622f1871d8f3c651022cf18fee8d3c614b624f1872d8e3c612b628f185058c3c6121620f186858fdc61336) (ReplayFast.packedGroup 6 0x2e210f56486d615b21ff89f5ac20045d6b17b11b5ac5a344d6b0b831d5ac98d4556b2135195ac36c4456b0bb11e5ac5d8c596b0d211a5ac2f44496b1fd31c5ac7ecc516b08f3185ac23c4416b0a4d1f9ac2c4c5e6b16ed1b9ac2b8c4e6b0a651d9ac37cc566b09d5199ac240c466b0b031e9ac5df462c12d3584058d4d613b609c2929ac3234726b0983149ac2c6c626b090b0b6d484d62f623e358bf18b8d61a2634349b1ac344411e126358bd88e8d63fc62a3586098c8d61cc622358bb18f0d612262c358bf18d0d611e22435868883942706b0801141ac5ec4606b0bb1101ac36c47fab0bd117eac5f446fab0b311e4049f5611420d409deac2c1457ab1e8d19eac5e0c47ab1eb91eeac26e45bab0bb91aeac5e144bab0c451ceac23a453ab20d518eac37ac43ab0beb1f6ac5fac5dab1feb1b6ac202c4dab0a0b1d6ac242c55ab0d0b196ac246c45ab0ddb1e6ac336c59ab0d3b1a6ac223449ab0cf51c6ac270c51ab09a3186ac7db43ff920d586008fd562f062f5591dc8dd564f2a275584058ed563e162b558bc58cd56123623558f4d8f5561ab62d5584468d55619ea2555873e8e556186229559e2a8c5561a82215586058f9561c162e5585058d956121626558f658e95612762a5585ed8c9566e2a225584d18270a78ab29b9162ace15468ab0c15122ac5f94104138558f468a1562f2a3055847688156139a3f9586348be5619363795850587b2a4f2b0c011dcac5e0c572b1ff319cac5b2c472b089b1ecac276c5b2b0e3b1acac35044b2b37151ccac268c532b09c318cac33d4432b088d1f4ac346c5d2b0a0b1b4ac222c4d2b1f8b1d4ac2d6c552b0c3b194ac7a34452b0c311e4acfc54592b09cd1a4ac25f4492b08ed1c4ac348c512b1795184ac7f94412b0a1504104fc563d1a2f158726831a26e2b1e8d138ac7db418d13b1586008ac563f623315858288c563d1a3d158bc18b45617fe3515973c894562f723915853c8a4561cf2311584bc884561af23e1585bd8b8562d8e361584e3898562fce3a158fe78a856195e321584d7888562f5e3c1584378b0562de2341585a1890563e8638159c348a05668d230159cc2880562eea3fe59cd28bf961c7237e58f5c89f9613723be585dc8af96128a33e586a788f96111e3de587378b796191a35e58fe889796137a39e586da8a7967f4a31e59732887966eca3ee58fee8bb9646ca36e5862d89b9614b63ae591dc8ab96101632e5850588b963fe63ce586c58b396113634e584cd8939616b638e586a08a3966b7230e584e6883961cfa3f6586ae8bd96124a1eac9bb2c5a744ecb28811db2c226c56cb080b19b2c206c3f6923658fee8f59618b62d65872d8d5961016256584858e5963fe6296585e58c5961836216584f48f99677b21fb49732c23246ccb0ae91332c396474cb1fdd1532c5de464cb0c5b1132c296c78cb1eb71632c202c68cb0a0b1232c7d7470cb0d8b1432c24ac60cb08991032c30544dd13fa58ba98be963ea637a5846989e961cc63ba586b18ae9615c633a58f9988e9610263da585598b6963d6235a58bea896962e620ad49cd2cac94534b3ca518d2cf514434b0c011f52c7f745d4b0c5b1b52c396c4d4b080b1d52c242c554b1ff31952c2f2c454b383906f44f29618022ca58f468d296477224a58fb48e2963fba28a5862d8c296101620a58ff98fc961b162f25844d8dc961a8227259adc8ec96165209cc9592c3004664b0b051192c8d147a4b23b91692cfd146a4b1fdd1292c316c724b0a5b1492c396c624b095b1092c202c7c4b0a0b1712c242c6c4b0d0b1312c7fcc744b0d8b1512c7d6c644b092b1112c5cac784b099b1612c2d6c684b0bcb1212c5b6c704b1fab1412c3504604b35b91012c2fa47f8b08c517e2ce9146f8b17a113e2cef64778b0cc115e2c2b04678b1ec111e2c5c347b8b0d5d16e2c28bc6b8b089912e2c7d64738b1ead14e2c26d4638b1eb710e2c223c7d8b1f3d1762c39f46d8b17391362c5de4758b1fd11562c260c658b0bb11162c7f8c798b08131662c398c698b0d631262c354c718b1f531462c3164618b17991062c5b6410053f4586008bd163e3a3745944089d16708a3b458b4d8ad161a8233458b8582c2a468b3e451ea2ca2045a8b089b1aa2c326c4a8b080b1ca2c282c528b0c5b18a2c2e2c428b3be90bee4f9163fba2e458f748d9161cb62645848582f2a748b1e8d1522ce114648b1fdd1122c316c788b080b1622c362c688b089b1222cd6e413993845854e8a1165102304586748811611363f8584058be163e1637858bc589e1616563b85862d8ae161ab633858bee88e1614fa3d85870a8b6161a2a3585846c89616186208209cc2c2c14530b088d18c2c7c34430b09451f42c2cd45d0b2df91b42c2bb44d0b169d1d42c2a74550b1f1d1942ca204450b0a2f1e42c39bc590b089b1a42c2d84490b0ab91c42c202c510b178b1842c232c410b0b2b1f82c316c5e0b0d5b1b82c5f744e0b1f5d1d82c7adc560b30051982c5a34460b0a7d1e82c23645a0b088f1a82c5de44a0b09bd1c82c7f44520b0bb11882c7f8c420b08131f02c384c5c0b0e631b02c358c4c0b0ae31d02c354c540b17b31902c7d4c440b0af31e02c3164580b0e591a02c240c480b17991c02c2f24500b0cfd05264c016119220059bfc8ffe619522ff9853e8f4e26ff3092913fcc223c77f3177915fcc26f467f31fd111fccff2417613df99be48204a5bf30c011afcc7a344bf31fdd1cfcc316c53f30a5b18fcc396c43f3095b1f7cc202c5df30a0b1b7cc242c4df30d0b1d7cc7fcc55f30d8b197cc226c45f3098b1e7cc7bac59f3168b1a7cc2f2c49f31fab1c7ccade451f309cd187cc9de441f30d411fbccd6e45ef30de91bbcc5b043dd127798fd48ede65fb20de895bcc7a3466f3085111bcc35747af3357916bcc2ca4668135798428895e63dd2397985f48a5e6477231799dec885e615c23e7984928d8425cf339d91b5c4d9e614161eea933cc2c1474f31783153cc292c64f30d4b113cc202c78f3170b163cc246c68f3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b141ec2e1c607b09db101ec5b6c7fbb171b17eec360c6fbb098313eec323477bb0a8d15eec328c43b933dd8bde88f766bba0ddc9eeec2c6c5bbb3e1d05464d7763d1a25dd854d8e7762db629dd84e68c77612da098290eec208c13853edd86be8360a5dbb375d05824db761cb626dd90408eb7612162add8b6d8b97265bb0c01116ec7ec479bb0b05166ec2ffc69bb17e1126ec204471bb0c87146ec36ec61bb0999106ec7d747ebb083d17aec94741131375d84cc89d763eba083c9daec7ec456bb0b0519aec5e0c46bb0bff1eaec25d45abb0dbf1aaec31dc4abb0a8d1caec266452bb1f5d18aec5c6c42bb083d1f2ec342c12b52e5d8f468d9762f06265d859e8e9761b060dfe952ec7a3464bb1783112ec5e7478bb1f9d06ee4b1763f62345d84ed891763fb6385d84058a1762e16305d848d881761a96331c9fcec2bd41c112f9d8430832026f3b0b8913cec7a8c773b364115cec5bd41385339d8fd888e762f063d9d84918b6761912359d84e189676181a36409ccec2a6c1399299d8bf483862633b1e8d10cec205c7d3b0daf174ec31bc6d3b274d134ec2eac753b17ab154ec7eac653b086b114ec202c793b090b164ec342c693b170b124ec226c713b176b144ec256c613b1f1b104ec20f47e3b1fdd178ec2a346e3b0d5d138ec3854763b09cd158ec35b411c9331d870488c7615ea0a8c9e8ec276c5a3b080b062d4d476107a251d84958e47614160a5a948ec375c623b1fed06b74847614160cca9f0ec2c6c5c3b201d06464d8763d1a261d8bc18e876151a2a1d848d8c8761a36221d9c348f07610162c1d85058d0761136241d84ed8e0763dd6281d84e18c076795a0894900ec5e0c7fdb0e5b17f6c2f6c79d937ed855187f724fdb17831df6c7fcc57db0e0b19f6cc40447db080b1ef6c242c5bdb091b1af6c316c4bdb0bdb1cf6c323453db2ced05464c7b62f0621ed84e58fbb617962eed84058dbb6121626ed84ed8ebb616362aed872d8cbb6191a22ed85468f3b6107a2ced8fee8d3b6144638ec9276c242c2ed538ed85518270a51db08751876c32bc41db31ad1fb6cd1b41bd12f6d8b468ddb63dda276d85f68293276db23f504f94adb64b5a083c99b6c334c46db0e630ba94f5b62d1a2d6d8b768d5b61bda0a4c92b6c90341705396d84058276a52db2cad04e14c5b61016216d844d827327cdb08011736c5a346cdb16ed1336c37b474db0c611536c258464db0a4d1136c320478db08731636c2b8c19c5346d9ed687a3248db0bcb1c36c7f2c50db090b1836c5c2c40db0b1b1fd6c396c5f5b08eb15d64deb616d627ad848d8eeb618b62bad8b728ceb6151a23ad870a820f27b5b208116d6cf6046b5b318112d6c7f74735b0d5d14d6c2db4139931ad8f46886b613963ead85e58bab66c5a36ad840589ab612163aad844d8aab61cb632ad841e88ab63fba3cad86ae8b2b619ba09cc9a56c20f4495b1fdd1c56c5d74515b16dd04e14c2b61cb620ad8fda8fcb612160c1a9796c270c6e5b09cd1396c2f6c765b090b054d4acb61a4a332d864885c52465b0c011e96c7a345a5b17831a96c2d244a5b17491c96c205c525b08571896c355c425b2a8d1f16cf9145c5b0aa31b16c5e0c4c5b09cb1d16c2f2c545b080b1916c242c445b09db1e16c396c585b09c31a16c5d741079242d8fd88e0b62f06282d85258c0b613b6202d87048ff3613862fcd857a8df362eba27cd841e8ef36729a0b1495e6c7a34679b178311e6c7fcc7b9b0e0b16e6c2c2c6b9b310112e6c202c739b090b14e6c5c2c639b0d5d10e6c5d747b193ecd84008bb362f6236cd872a89b36701a3acd86a88ab3616a232cd84c888b3619023ccd8708823c2599b364d06004d336180224cd8f468e336169228cd86238c3366a1a2a8c9066c20047e9b17b117a6c7b846e9b09e1072849d363f623b4d85828ad362f06334d853c88d361cf208c49ea6c5d745a9b0cf51aa6c20f44a9b08951ca6cd9e414b5294d85828c5361c0a214d8bfe8f93619ba09a29726c34a41399364d85f4899361bd23a4d849489232549b0c011926cf134449b092906a04f1362f062c4d8ff98d1366202244d98268e1361016284d85118cd42609b1e8d1026c5e0c7f1b1ff317c6c382c6f1b0b0b13c6cc404771b080b15c6c242c671b170b11c6c22b47b1b0c5b16c6c2f6c6b1b169b12c6c2734731b1fdd14c6c33741385318d8400886362f623e8d8fa88ba3611a2368d866889a36126a3a8d8fd287f52551b0c011946c2c14451b1e8d1e46c5d24591b17671a46c36643dd1248d85d483502711b0c7d06914a23617d2308d93ea87ba2411b0b051f86c5d9c5e1b0d9913604dc3611c608329386c2e0c761b0a631586c2d8c661b2df51186c398c7a1b17631686c7df46c19350d8fd8894361396390d85e58a4361016310d84858843614963e0d858d8d8e25c1b16c905b44d8362ee6260d84f98e83612862a0d85d18cfd2641b0bd91106c3764781b08851606c2e64681b09bd0701490361b4631609c06c3954501b1e9106a84c0361002200d8b468ffd616c62ff585c98dfd63f6627f586408efd616d22bf586e48293267eb0cbd058148fd6149a3df58bb187eca5beb0a631afac82e44beb0e631cfac368c53eb177306814c7d61caa21f58b928fbd665ea2ef58f488dbd61aa226f587328ebd62fc62af58bb187f4a65eb0801117ac5ec479eb0e55167ac5c9469eb0e65127ac2f4c71eb1fd3147ac398c61eb1763107ac298c7eeb091317bac5f8c6eeb0c8113bac23c476eb0e1105a84add62ec617e299bac2c1446eb17831ebac28145aeb09051abac31a44aeb09c31cbac7b2c52eb0a0b06ed4c5d62f06217584ed8f9d61c762254973ac30046ceb08e1133ac7b0474eb36b9153ac2c1464eb1e8d113ac5e0c78eb3869163ac7f7468eb088d123ac323470eb0c5b143ac296c60eb0e5b103ac33d47f6b080b17dac282c6f6b090b13dac226c776b09db15dac38ec676b099b11dac306c7b6b09c316dac24146b6b09a312dac7db4736b207114dac2734636b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8d14a9c5e0c62a7085110a9c7d747ca708d51729cc6b46ca734431329cf77474a73d811529c2fa464a70c5b1129c256c78a7090b1629c7a0468a717811229c202c70a70d0b1429c5a2c60a70d6b1029c5dac7f270a9b17c9c2b846f2709db13c9c5c6c772709cd15c9c270c67270c8d11c9c28947b271ff51b7e4b64e2d1a3593855c8964e176a399395498a64e7dc6319398498864e12ca3e93861688f0a5d270ab51b49c5c947585269384c18ea4e17fa3c829549c5a3465270bb51149caf8c79270a4d1649c7c9469270e651249c2f4c71272f430fe94a24e2efa09429849c5bcc412709f31f89c37cc5e270e631b89c5d8c4e270ae31d89c378c56270b631989c2c4c7d99231384fe8270a7a2708f904784b44e2fc6351386898fb324a2708011c89c5a3452270b631889c2e4c42271fd31f09c35a45c270b691b09c884c4c270a4d1d09cc03454270e2d1909c2c8418c9221384008f04e3e4a2c138f548d04e18ca24138fa083202702716c91409c2b246fc5301384008804e2d1a3fe38f648bf8e139237e3864089f8e3d520a4c9df1cb90c2d192be38bd98cf8e3f6623e384398f78e1cc62de38bb18d78e15c625e386f18e78e1a2629e386718fb3263c70e2d05264878e3fc627629f71c5dcc5dc72f4304794db8e4ec626e387098eb8e59c62ae385718cb8e174622e3865e8f38e15e60b029671c2e0c69c71fe31271c384c71c70e631471c2b8c61c716f31071c2bcc7ec7256d1e914bd8e42c60a629bb1cc2b4107927639c1a8ed8e1a620db095b1c95b41a0533638b4688d8e2ee63d6386798b58e1cc6356384718958e2f6639638bc98eff252c709c318b1cad9413b5216387318f98e1bc60d509731c5a346cc70b831331c264c74c717931531c398c64c708e31131c5ecc78c716f31631c33cc68c70a4d1231c95b470c709431431c22f4160530638bb18818e16063fa384f9895b25f470e551b614de8e160a27a38bc18ee8e13862ba385518ce8e1c0a23a384468f68e118a2da38f7c827d26b473e430f464968e3d1a39a3858e8a68e143a09cc98d1c2c14434728811f51c36645d47089b1b51c2a6c4d47080b1d51c242c55470bab1951c246c4547094b1e51c2f6c594738231a51c323449470a8d1c51cce745147342304624c28e3d1a20a38bee8fc8e13462f2384968dc8e14da2a229391c202c14953b23872e82c6256471e8d1991c31b446470e6d0bca4f48e12862d238fbe8340a6a4720c314614948e2f62392393018a48e6a06312384788848e2ec63e2385e88b88e11f2362386888988e3e261f089d11c7fa42e312a238f468c88e3d3a222384e68f08e17362c2384058226a68471fb11211cde742f05382385828a08e3f12302384248d9024047080b1fe1c246c15192fc38ff18df0e1c2627c387318ef0e15c62bc38b798cf0e15e623c392b682c0a7b870c0116e1c7a346b873bd912e1c5b9473870ae514e1c23b463871ea510e1c27a47d871fc106a04bb0e3d4a0d409b61c5c944d870cb51d61cc7d4558709911961c2fd4628522c39a818f30e2ec62cc386298d30e12a6299c9261c980c718721431a814a30e136a30c38fe882ec241871fe31fa1c304c5e870e631ba1c5d8c4e870a631da1c244c568717e31f664cd0e2e622343857e8f50e2e4a2d4386d88d50e1a6a25438ff18e50e1cc616b294a1c2d84193d31438fff8990a42872b7517c14f90e677235dc9721c27b46c8717ed05264990e1aa23a4386f18a90e1cc6324385198890e12663c438f7285a5258870e6305314d10e160a24438f468e10e133228439eee8c10e107a204384858fe0e16ba399c97c1c5ec46f070e5513c1c354477070b5115c1c26446c69338384e188e0e3dba3d8386ed8b60e1416085a9ac1c20044b0717b31cc1c7ecc5307087318c1c398c430717631f41c2b8c5d071fe31b41c338c4d070db11d41c320455070a211941c38c442692283989a8396a79071e8d1641c5e0c690709831241c360c71070dfd1441c7ef46107087d17964820e10fa09cc9f81c7a345e07176d1b81c25b44e0708e51d81c38541bb92b0384768273266070d5d1181c28947a07083d1681ce5343e29350384008940e16c6390385c98a40e3f6631039ffe8840e5eda3e0385b48b80e1ad2360385648800a4c0708011d01c244c54070d131901caff4440725fd1e01c398c580717631a01c7bb448070ac91c01c264c50070b631801c35a440071ea906404fff62d1a2ffd85c98dff63f6627fd97b68eff65c1a0a4c95fec5a3467fb0d1311fec97f47bfb176316fec5b246bfb1fb30526497f6122639fd86898a7f61cc631fd8bb1887f613263efd8fd98bbf65eda0b689b7ec2e9411c926fd929e85e0a75fb16dd157ec270c65fb09db117ecb17479fb080b167ec203469fb091b0646493f62d4217889c7ec2c1451fb0dbb187ec5be465b920fd9b1a834627efb080117bec39845f39377d8b51823124efb1e8d1dbec5e0c56fb36dd19becc60446fb2c7d1ebec39345afb0d5d1abec37744afb327d1cbec270c52fb09db18bec376c42fb2c5d1f3ec202c5cfb0a0b1b3ec246c4cfb085b1d3ec323454fb080d0f6e4c9f62f06227d85518f1f611462534963ec7a3468fb1783123ec273470fb33bd143ec202c60fb0a4b103ec276c7f7b330117dec270c6f7b0b1b13dec27f4777b090b15dec5b6c130533bd86ad88ef615b63edc9edec30045b7b1e8d1adec33d44b7b175d1cdec20f4537b0c5b18dec296c437b080b1f5ec282c5d7b089b1b5ec262c4d7b1eeb1d5ec30ec557b24bd195ec2734457b1fa91e5ec3504597b09c11a5ec7f04192924bd85828e2f63d1a28bd84288c2f6165220bd85568fcf62d5a2f3d87148dcf61a46273d864a8ecf62ff20c90959ec242c667b0d0b119ec256c7a7b083d169ec7f746a7b0d5d1aee494f6191a393d85468a4f6101a313d8ffa884f619ea3e3d962e8270a5c7b090b1b1ec252c4c7b0b1b1d404e8f61ac60d92951ec5e0c647b0c5b111ec396c787b095b161ec8204687b080b121ec242c707b) (ReplayFast.packedGroup 6 0x319b84b68866e1ada3e9b85b68ba6e1216369b841e89a6e5dba3a9b84e18aa6e1556329b8bb588a6e72163c9b84ed8b26e58ba349b84058926e1236389b86468a26e151a309b86fa8826e1b123f1b870a8bc6e1472371b847289c6e6d163b1b98258ac6e15f62c8a998dcef8c1cc9231b8f468f46e2f422d1b9e0d8d46e4836251b85b68e46e1ac2291b8fff8c46e7036211b846a8f86e6c7a2e1b98d68d86e1216261b86f48e86e1c162a1b8bb58c86e45d6221b85b082f5a78370d61160dc391c68373bab1cf94906e60362a509c0dc5f5c503725cb1cf94c06e11aa201b904087f727fd70c0117f5c7a346fd70b5513f5c283477d7317515f5c5db467d70a5511f5c36447bd71fe916f5c35046bd71f110f8c497ae117239eb92898a7ae2ec631eb8bf1887ae1a262f829f75c2f6c13852eeb865c8dbae4a2626eb85b48ebae2ec62aeb84c98cbae58862d129175c7d5449d53ceb85828b3ae115234eb8b7c87ca249d70c011c75c5b9451d70ae51875c38945d8520eb8b60837a27ed731f304ef4bdae3d1a376b8bc189dae5ad63b6b86c18adae1306336b861188dae12da3d6b84fe8d0aa5ad717831ab5c2b6c4ad716db1cb5c202c52d7090b18b5c276c42d70e5b1f35c20f45cd71fdd1b35c388c5319266b9dec8e9ae6fe62aa09535ceeac64d717bb12e5489ae2f063c6b856e8b1ae3fba346b9a34891ae18aa386b862d8a1ae3fea2d349835c5a3440d72be31fd5c924c5f570e551bd5c29344f573d6d10794eeae18022bab8fd88ceae3d1a23ab8fff8f6ae2ea22dab8b688d6ae3da225ab859d8e6ae108e29ab8f638c6ae2f8e21ab87138faae194e2eab86d38daae14ce26ab87338eaae15e22aab846a8caae635a22ab92998f2ae7bba2cab84858d2ae155624ab8bb58e2ae153628ab8bad8c2ae2db620ab93e58fcae70562f2b84e68dcae135a272b8b938ecae116a2b2b96958ccae1ace232b86c18f4ae16b20d7c9695c5a346a570ab91295c9d8c72571fe31495c384c62570e631095c2b8c7c5717b31715c5bcc6c570af31315c29347457256d1515c5af464570e031115c2df478570afd1615c20e4158d342b84e1890ae7a3a1fdc9c15c7a3450570e291815c22b440570d291fe5c7fe45f97083d1be5ce4743d5527cb8f468ef2e2f422bcb85b08cf2e1bd223cb86138f72e2dca2dcb85728d72e2d5a2b0292e5cc72c54a139cb84e68a72e58460ada98e5c300443971e8d1f65c5e0c5d9708511b65c23544d9725331d65c343c55973d811965cd8f4459720811e65cc604599731ed1a65c9fb44997346d1c65c7d7451970d5d1865c242c41971fdd1fa5c37a45e972aa11ba5c27344e97168b1da5c2b2c56970aab19a5cd774469717a11ea5c5b045a970cdd1aa5c2b744a97096d1ca5c2b8452970ca918a5c270c42971f211f25c25645c9709db1b25c20e44c97080b1d25c246c54970c8d1925c37d44497390b1e25cda2c5897304b1a25c5a7c48970afb1c25c25bc50970e1716454c12e6316204b9ac58fe2e67162f8b96458de2e169e278b8f8f8ee2e19de2b8b904587dba6717087f11c5c5b7c7b17083f16c5c822c159d358b86c38962e1bf6398b863d8a62e411617fa98c5c2d5c431709e71f45c225c5d17208b0b8b4da2e198e268b84b38ea2e104e2a8b85938ca2e124e228b849c8f22e1b6a33429645c7bdc69172f0b1245c29bc7117172f1445c34bc6117094f1045c2ae47e170bb519a14bc2e6616370b948589c2e19fe3b0b86ef8ac2e5a160e3e9985c27fc46170bdf1e85c2cfc5a170ab91a85c2ed44a1720c313b14e42e2d3208b69485ce82c62171fdf1085c7cfc7c170dcf1705c830c6c1708b51305c24e44ec53a0b98f9837da541737ad1905c202c44171ff31e05c292c58171f9b1a05c91b448170de91c05cdfcc5017176b1805c242c40170b1b1ff9c396c5fe723f30fee4dfce180227f385728efce2dca2bf386d08cfce1c4a0d4091f9c7ec47be70c8d16f9c2a346be70c8912f9ca9f41c1139f386878dbca53e7083906344c7ce1caa21f392498fbce57c62f729779c2d8410bd36f3989989bce44e638d29d79c7d5455e72bcd15394cbce3d1a22f384ed8f3ce17b62cf384058d3ce121624f3862d8e3ce153628f394d687f7261e709391a9c483ce3f8a09649fb9c228c13052f739eb68b64a6ee70c0113b9cc40476e731ad15b9c20f466e71ee911b9c2fa47ae70c5b16b9c296c6ae708a112b9c202c72e70a0b14b9c350462e70ceb10b9c7bac7ce70cc11739c7b046ce70be50f8a499ce3eaa3a7398808a9ce635a32739dec82fa244e717bb12394f1ce49262c73872a8d1ce2e4a08649239c300470e71fb11439c7a3460e708511039ca9447f6708d517d9cc7b46f673ddd13d9c7ba477670be915d9c242c6767346d11d9c22847b67168b16d9c7cac6b670a9b12d9c5d6c736716db14d9c2b4463671ed110d9c7a047d670af11759c2b846d6725331359cadb4756717831559c214465670c5b1159c296c7967095b1659c202c69670a0b1259c342c71670ceb1459c276c6167098b1059c7aac7e67171b1799c270c6e670c911399c7fe476670c8d1599c7fd466670ca31199c2b647a670be51699c260c6a673303053e494ce19ea39338bae8a4ce62ba0a8c9899c2c1442670bf91f19c934c5c6738d31b19ce8cc4c671f5d15284e8ce18022a338fd88c8ce3ffe223394198f0ce2fc22c3384088d0ce13f624338f8c8e0ce11aa351c9419ca94460670c011019c7a347fa7085117e9c23546fa731ed13e9cf77477a7083d15e9cf60467a71ee911e9c2fa47ba7090b16e9c316c6ba70a5b12e9c7a0473a7178114e9c23b463a70b6d10e9c5a2c7da7176b1769c202c6da70a0b1369c2b8475a738691569c20ac65a7092b1169c239479a70a8d1669c7fa469a709150f8c4934e41a638d38bff8203a51a72fa31869caf8c7ad920d386008fd4e3f622f538fff8dd4e6aa627538bf08ed4e10222b5384fd8cd4e3eba2353846a8f54e3e322d53928e8d10a6aa72a5112a9c300472a7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5b138bc256c762f080b158bc282c662f090b118bc342c7a2f0d8b168bc212c6a2f0a4b128bc5d2c722f082b148bc33ac622f09db108bc38ec7c2f0ccb170bc24ac6c2f1eab130bc7bac742f176b150bc5c6c642f0be5110bc270c782f0b23160bc3374682f31e7120bce79c702f1f3f140bc2ddc602f08b9100bc9d8c7fcf1fe317f3c204c6fcf0e6313f3c358c77cf085315f3c5ecc67cf16f311f3c394c7bcf0a4d16f3c250c6bcf16c912f3c2974533939e7865c8a79e78ce216698f3c300443cf1fb11f73c2c145dcf1e8d1b73c37e44dcf1f5d1d73c382455cf0c0d1973c268c45cf088d1e73ca53459cf176d1a73c7fa449cf3f671c73c5e2451cf0ab11873c2a0441cf1f2115b34fd9e18022f6784288dd9e2f22276785408ed9e2e422b679e758cd9e69a60ce491b3c7f8c7acf0e1316b3c398c6acf0ae312b3c5ecc72cf16f314b3c2bcc62cf2f6d15b14859e3f623e678ffc8b99e1912366784448999e112a3a67862e8a99e116e32678bbb8899e199222c29e33c7ec458cf0b051a33c7be448cf16f91c33c382450cf16891833c303440cf088d1fd3c5dd45f4f2523045b4de9e180227a785828ee9e2f062ba784288ce9e2eba23a785fc8f69e12462da78bfc8d69e107a25a7862d8e69e14b629a784ad8c69e101621a785058fa9e1a162ea785258da9e19d626a784c58ea9e3dd62aa78b8d8ca9e50f622a785f28f29e7a9a2ca7858a8d29e1b820c909253ceb1c714f2bc71453c2c14614f168d1053c275c7e4f16d71793c2cdc6e4f0a471393c5aec764f0bd71593c2d9c664f17b51193c7cdc7a4f08371693c2ae46a4f27631293c7f8c724f08131493c384c624f0e631093c358c7c4f0ae31713c214c6c4f0d531313c5ecc744f16f31513c394c644f1f531113c2bcc784f0a4d1613c95b4684f16bd1213c380c704f0b031413c2bf4604f0bcd1013c20b47f8f179917e3c21646f8f0cd713e3c5be4778f299d0fab4af1e579a33c78f7b88f1e18023dc78f468b71e75e635c795508971e77b239c78fd48a71e16da31c784768871e1a823ec78fee8bb1e3f8236c7872d89b1e49da0ce49d63c5e94558f0af71963c339c798d22c785e8823c2798f08f71ba34b31e2d1a34c786f18931e2fc638c787318a31e2ec630c78bd98831e3fa63f4785268bd1e77f608649ba3c30044e8f25fb1da3c2a54568f0e5519a3ccc1c468f2bcd1ea3ca51c5a8f175d1aa3cddcc4a8f3dbd1ca3c83ac53f5294786008c51e3f62214785828f91e3d1a2e478bc18d91e10a2264797038e91e19ba2a4784b68c91e16da224784e18f11e3dd22c4786f48d11e13b6244786ed8e11e2fb628478fed8c11e2d82204784058fe1e14162f8786858de1e2e16278786a08ee1e3d162b8784658ce1e2dd62387862d8f61e3e962d8786558d61e15d6258786a58e61e2e4229878f908c61e5dba218785f28fa1e14722e8786548da1e3df2268785ac8ea1e19222a8787048ca1e3d0622878bc48f21e1bea2c8784868d21e2e2a24878be28e21e6b1628879b838c21e12ce208785938fc1e198e2f07855c8cd0a6e0f3c731383c2cfc760f3c731583cc7cc3e7d33078b4688c1e166e3d0785238b41e2d76350795f18941e4926390785268a41e106e31078b468841e2e4a3e079dfd8f1ca5c0f17831b03c7f744c0f0c5b1d03c296c540f0e5b1903c202c440f0a0b1e03c242c580f0a4b1a03c276c480f0e3b1c03c2d6c500f0c1b1803cafec1385200795f18ffee49262ffb9e398dfee2e4a27fb85268efee3f9a0e6495fdc7ec467f70b0511fdc7ed47bf709fd16fdc7a0c6bf72c7b04d1497ee75f639fb856e837da53f70b0518fdc5d7443f70bf91f7dc27e45df7083d1b7dc32a44df7211d052d4ebee18022afb85828cbee10a222fb8fee8f3ee18b62cfb852d8d3ee1cb624fb84ad8e3ee101628fb85058c3ee121620fb86858fdee14962f7b86758ddee13b6277b84c58edee16b62b7b860d8cdee2e36237b973d8f5ee2eba2d7b85fc8d5ee2ff2257b943d8e5ee17ca297b8feb8c5ee7a9a217b9bb98f9ee13820c90973dc5e0c6cf709c3133dc7ec474f70b05153dc7ed464f709fd113dc7a0c78f73175163dc35f468f70c0d123dc7be41c11387b9ddd87ed250f71fb1183dc2c1440f717831fddc248c5f7717f91bddc22344f77080d07044eeee2f062bbb84e18ceee3fea23bb84fe8c5d27b770e3f16ddc22e44a1535bb9c69896ee2fee39bb86078a6ee2f7621ba98ddc9d6c3d7521bb857b8faee75762ebb84238daee3d8e26bb85338ed6a75771e8d155dc8aec657717a11a8d48aee68763cbb8f4c8b2ee19ce34bb8f46892ee2f0638bb8fff8a2ee11ee30bb9dad882ee150e3f3b84338bcee3ebe373b846a89cee60363b3b97b58acee4a66333b9eee88cee64b63d3b90408b4ee19ba353b86b6894ee13fe393b84858a4ee17be313b841e884ee13863e3b8bb58b8ee13b6363b8405898ee12363a3b85468a8ee1c2a323b859f888ee11ca3c3b8fcf8b0ee3fda2fa29a1dc7ec448771e8d1c1dc5e0c5077379b181dc23544077301b1fedcbdac5fb725331bedcf7744fb7325b1dedc820457b70cdd19edc25b447b70d6d1eedc2db45bb7090b1aedc20f44bb72edd1cedc270c53b70aab18edc5dac43b7390b1f6dc276c5db72c5d1b6dc202c4db7091b1d6dc323455b70a8d196dc37d445b70d891e6dc385459b70a391a6dc239449b7368b1c6dcdd6c51b720db186dc39ec591520db9dad8fd6e150e2f5b998587e7a6eb70b6713adca9ac73e53b5b86008ad6e3f62335b8fff88d6e46363d5b97cd8b56e2ea2355b8b688956e3da2395b859d8a56e1c4e315b846a8856e5ed63e5b9eee8b96e1ace365b84858996e15563a5b8b938a96e3e6a2d2a992dc5e0c44b70add1e2dc7f7458b70c5b1a2dc256c48b7080b1c2dc342c50b709db182dc5c6c40b709c31fcdc7fd419192f9b93cd8a9426f371fff1c0d49e6e3f623b9b8f468ae6e2f06339b846a88e6e60363d9b9b1e8b66e4102359b97b58966e4a66399b856e8a66e19ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec7100fc389c7fdf0ca717f7c2e9c6fdf0a6713f7c399c77df178115f7c2bc467df09f111f7c23547bdf253316f7cf7746bdf090b12f7c35ac73df176b14f7c2a6c63df16db10f7c27347ddf0d5d1777c20f46ddf0c5b1377c256c75df080b1577c342c65df0a4b1177c276c79df171b1677c270c69df0c8d1277c328c71df1ff51477c260c61df0ba51077cf1047edf0d6717b7cc7cc6edf0c2713b7c289411c93b6f8bdd8adbe6ade336f9eb789aba46df08d515284f5be13de2d6f858f8f9ba6adf1fff12b7c5f3c72df0e2f14b7c7abc62df1faf10b7c2354715d3e6f86008b9be3d1a366f8fff899be4d5e3a6f84e28a9be1b8a326f8bb7889be143e3c6f8b8f8b1be11aa346f9299891be7bba386f980d8a1be1216306f8bb5881be11ca3faf86b78bebe5d5e37af847789ebe57c63baf90d78aebe2f0633af864688ebe12363daf84058b6be13b635af84e1896be64fa39af844f8a6be7ada31af97d182bba435f17831f57c2a8c67052eaf9d7e85e0a6d5f0a0f1c5749abe54a23aaf846a8aabe141e34ae9957c32e4498522af8bb18f2be7f460d029657c3954592534af86878e2ba495f281b0b9b4e2be3d1a28af90408c2be63023a2e9057c7ec47e5f1e8d1797c5e0c6e5f17ff1397c7ffc765f09751597c35d4665f09971197c37bc7a5f0cbf1697c26fc6a5f1fbf1297c257c725f08d51497c2234625f091b1097c5c6c7c5f080b1717c342c6c5f089b1317c256c745f09cd1517c35741079322f8f46888be2e9a3c2f8fa68b0be119a342f8666890be135a382f87268a0be3fee302f9add880be166a3fcf91e78e34a5f9f09df1be7c96dc147d27cf9eb68ef3e4ada2bcf8f5e8cf3e3e720b0291e7c5eec5d9d3dcf92db87fea5b9f17831ae7c2b744b9f1fdd1ce7c316c539f080b18e7c37ac439f09db1f67cae4472812ecf8ba38db3e2fee28ce9367c8cdc2fa93acf84008ab3e2f6632cf843988b3e1cc63ccf85718b33e3fc634cf86718933e1b6238cf859883202519f2a511867c3004419f1fb11fa7c2c145e9f17831ba7c23544e9f31ad1da7cb5ac569f0c0f19a7cde9c469f3f8f1ea7c8e3c5a9f0a691aa7c8f1c4a9f304f1ca7c7ba4529f0de918a7c5e84429f16c11f27c929c5c9f0d411b27ce42c4c9f17211d27c7c84549f0df91927cbb74449f0c5b1e27c202c589f0a4b1a27c5d2c489f09db1c27c3824509f37370bc44c13e3d1a204f85b68b81a7f1f178317c7c7fcc6f1f0e0b13c7c202c771f090b15c7c316c671f0bdb1cc648e3e18023d8f8fd88b63e3d1a358f8bc18963e681e398f856e8a63e3fba318f862d8863e14b63e8f872d8ba3e12b6368f840589a3e14163a8f84858aa3e1a16328f852588a3e10563c8f86958b23e1bd6348f844d8923e13b6388f871d8a23e7776308f84958823e2e563f0f8f558bc3e16b6370f8bb589c3e18363b0f8b8d8ac3e1386330f8ffa88c3e13463d0f84468b43e7552350f94a68943e2eda390f90388a43e1c12310f8fcc8843e2f2a3e0f852a8b83e14fa360f8bf28983e1b223a0f86a08a83e3f6a320f86728883e2d823c0f85608b03e7fd621b49a07ce03c501d240f86b08275a701f0d61046b4a03e456e300f9e5b8803e494e3ff7847b8dfda5fef0a2d05b44dfde100227f78bd88efde2d1a2bf78fff8cfde41ee23f785628f7de2d8a2df78f628d7de2ef625f786e38e7de120229f78fb78c7de1caa21f784328fbde17a62ef78be98dbde3fa626f787318ebde1ac62af78bb18cbde122622f78f718f3de19662cf78bf18d3de5f0624f785a88e3de162228f786848c3de16120bd4907bc20047eef17b117bbce5dc6eef2db713bbc2c0476ef1ee115bbc278466ef0a8711bbc37ec7aef0e5516bbc25446aef2cc712bbc5c942ff5397784008a5de2f6231778f80885de11a23e7784338b9de124e3677872a899de164e3a77845c8a9de1b6232778b92889de3fc63c7785098b1de1cc634778471891de2f66387784198cc6a50ef168d183bc2e0c40ef0e551fdbcaf8c5f6f24931bdbc25944f6f23b71ddbc28f4576f0e3d19dbcfb8c120523b78b468f6de63c62eea96dbc339c6b6f08b914db496de2d1a39b7872a8801a536f3eb718dbc2f7c436f250b059f4fade1bee2eb78b468dade1caa26b795f18eade49262ab785268cade77c620f2915bcb2dc796f1e99046b4b2de494e34b78f7b892de2f6a38b7847b8bcda516f09bd185bc7f44416f0bb11f9bcf7e418b12f37857b8b4da6e6f0c0d04e149cde137a3b378fe88acde3faa333785d888cde19663d3786b18204a5a6f08011a9bc5ec44a6f168d1c9bc2e0c526f2bd7189bc8b5c426f1f011f1bc7d445c6f08d11b1bc219c4c6f09671d1bc2c9c546f08b9191bc5ac4446f1fe31e1bc384c586f23671a1bc398c486f0ae31c1bc7df4506f17b3181bc5bcc406f0af31febc250c5faf0a4d1bebcbdb44faf256d1debc36f416052bd784008cf5e2d1a23d785808f75e150e2dd786c38d75e117225d790668e75e1bc629d78bf18c75e1cc621d78bb18fb5e2f662ed78b798db5e11e626d785268eb5e5eda2ad792b68cb5e2d7a0b02916bc200479af17b1166bc5a3469af2d57126bc292471af0e49146bc225c61af08b9106bc39a47eaf099317abc5e4c6eaf0e6313abc238c76af091315abc284c66af0db111abc2ec47aaf0d3111634b55e160a35578b468955e1706395785ff8a55e3ffe3157974b8855e147a3e57849e8b95e1a7a365785c68995e3f063a57859f8a95e1172325793b18895e3fc63c5784098b15e1cc6345786b18915e10a6385787298a15e3ea6305784e98815e19663f9786d98be5e12e63797872e89e5e7b2e3b9784bb8ae5e2df23397862788e5e3fa20c589ecbc5fa45b2f17ff1acbc7ffc4b2f0e191ccbc3464532f0ac918cbc3444432f0c251f4bc23d41ba92e978b468da5e512e2697841e8ea5e5dba2a97862e8ca5e161e2297865c8f25e116e2c9791618d25e159224978b648e25e6b060a4c944bc5a34612f0b83104bc5e0c7e2f0c5b178bc296c6e2f) (ReplayFast.packedGroup 6 0x68412ae0c2d24cb83174922e0c2aecf3830ccd2ce0d3304d3830d6124e0caa34e383176728e0c272cc3830bcb20e0c7f2cfd83362d2f60c8cb4dd833e452760c202ced83090b2b60c5c2ccd8316dd2360c5a8cf58334cd2d60c5d2cd5830e6b2560c2c6ce5830e5b2960c23acc583088d2160c20f4f9830e152e60caefcd9830b61048b53306160a74c18fc495306161a64c186b08d33289830c013c60c7a34b18309c53460c371491830bc53860c33eca1830b1f3060de104818374413fa0c7f74be83083d37a0c31749e836b413ba0d7a04ae830a4b33a0c2d848e83080b3da0c35bcb6830b6b06725ad06ca824b4185bc9cd0688825341858298d062f06434185b59f5062ed65d4184059b50612164d4184ed9d5062f5655419bbe8270aca83080122a0c2e0cf28317832ca0c2d84d2830a6124a0c7e84e2830d6f28a0c3204c28317b520a0c3394fc830a632f20c2d8cdc83089f2720c2dacec83176b2b20c398ccc8317632320c202cf483090b2d20c2fccd48309f32520c276ce4830b1b2920c95b4c48309c32120c2c8cf8830aa32e20c250cd883088d2620c32f4e0817441872d95106121664418bb59110619ca371ebc20c5d74b0830cf513e65a106635a484185b097e02e08317750fe154106113660418f7590106139a7f8186ae8c2fabf037e0127c05be06478e09cca7c0c7a34ef0371812bc0c5beccf035c8123c0d5a04f7035e812dc0ca2fcd7032bcd25c0c37a4e7030be929c0cf6f4c7032b6d21c0c2c14fb0317832ec0c316cdb03095b26c0c202ceb030d0b2ac0c276ccb031fab22c0c270cf30308c52cc0c2414d30316a324c0c7a8c7a617181b7808e03aa3030b1530c0c223483030d9505f25fa063eea08f0af40c7ec4dd030b052740c7e24ed030849070455a063d1a66818bc191a0614967a8186a596a0610166a818b8592a0618b672818fed94a063fba6281841e90a061aba7c818bae8a5b2b9030b053640c5e0c9903089b3a40c2a6ca903080b3240c242c89030bab3c40c316cb1030bdb3440c7f749103083d3840c5d74a10309c33040c5a8c81030aa33f80c2314be031f89103c5bc06160a4f018f469dc06579a570186f499c0617d247018bdd9ec067b7a5b0191e39ac0686024b0184e69cc06ea0253018fc498c06161a2078a180c3574fa032fdf2e80c2894da0336c7041e5340649da0e5aba80c2c14aa031e8d3280c5e0c8a0332f33c80c2734b20309c33480c226c9203080b3880c2eaca2030c5b3080c2314820316a30fee5f80618025e018fd89b806160a4e018f469d8062f06560185bc99806148a460185c29e806645e5a019cff9a8064bfe4a018bf09c806182252018b40988061702420186f89f0062df65c019ea69b00666064c0184e69d00611365401864d990061536440186b09e0061016580185059a006121648018f5d9c00611965001862d98006189640018f658fffe19562fff85ed8dffe1bd227ff85f48effe3fba2bff976e8cffe116223ff84e18f7fe19522dff84518d7fe12b229f292ffcde9c5efd39ff84008a7fe2d1a31ff85c1887fe17fe3eff851e8bbfe1c7a36ff85c689bfe3f1a3aff8fcf8abfe1ac232ff8bda88bfe14c23cff8fd08b3fe13fe34ff8640893fe157238ff85318a3fe1cc630ff8639883fe2ee63f7f860e8240a5eff0c011bbfc7a344eff17831dbfcb6fc56ff1fdd19bfc20f446ff2edd1ebfc35745aff09cd1abfc226c4aff0c9b1cbfc2a6c52ff080b18bfc282c42ff090b1f3fc5aac5cff0b6b1b3fc246c4cff1f4b1d3fc25ac54ff0bdb193fc270c44ff16dd1e3fc2a8c58ff20791a3fceaa448ff088d1c3fc7fe450ff0e15183fcaefc40ff28bf1fdfc37a45f7f0be91bdfca9344f7f0aa11ddfc7a842f112bbf86008cefe19ca23bf85d28f6fe134224fc96dfc7a346b7f178312dfc316c737f0a5b14dfc396c637f080b10dfc282c7d7f090b175fc7fcc6d7f089b135fc276c757f1eeb155fc5dac657f09cd115fc270c797f0dcd165fc3574697f0b23125fcacfc717f30bf145fc358417ad30bf8fd8882fe3d1a3f3f85f48bcfe7056373f8b5689cfe19123b3f844483252567f17b5199fc2894467f0ce51e9fcbf7c5a7f253f1a9fc35843e6d253f86b08e4fe1002293f85c18c4fe17fe213f841b8f8fe14c22e3f8fd08d8fe1572263f86408e8fe4e1a2a3f85318c8fe16c6223f87318f0fe2ec62c3f86398d0fe2ee6243f84f98e0fe183a283f92b68c0fe1286203f847e8ff7e197a0e0297efc30046fbf2aa113efc99cc77bf0b2915efc36841a8133df840588f7e12163ddf844d8b77e1cb63a2e9aefc5f14162925df8bc18e77e705629df8491892f263bf0c0110efc7ec47dbf1e8d176fc5e0c6dbf1fff136fc947c75bf279f156fc390465bf0941116fc5b4479bf1ed1166fc389c69bf0ba7126fc399c71bf1781146fc2bc461bf09f1106fc23547ebf253317afcf7746ebf090b13afc2aac76bf0d6b15afc5dac66bf0a9b11afc5b6c7abf09cd16afc35746abf083d12afc316c72bf095b14afc202c62bf0d0b10afc292c7cbf09db172fc5c6c6cbf09c3132fc323474bf0ca3152fc7fd464bf0df5112fc20e478bf0983162fcf10468bf0ba5122fc5c9c70bf0ac7142fc359c60bf16b5102fc24e47f3f276f17cfc309c6f3f0b6119a149e7e18023b9f96cf8ae7e1882339f852088e7e3e0e3d9f968f8c6ea5b3f1e8d1acfc5e0c4b3f3e9f1ccfc5b34533f1ecd18cfc230c433f2d1f12574fa7e18022e9f8f468da7e46de269f95288ea7e4e3e2a9f9b578ca7e138a229f86e28f27e143e2c9f90408d27e7bba249f976e8e27e1216289f86db8c27e2ed6209f8b4c8fc7e11ca2f1f930f8dc7e16c20d6e938fc3004763f1e8d158fc2d24663f0857118fcc7b47a3f2a8d168fc7a646a3f0d61130f4947e3ffe391f84ce8a47e2e0e311f86d38847e3f2e3e1f860f8b87e3efe361f90b78357a4c3f0ae7110f4e87e1caa2a1f95f18c87e77c625ea910fc3004783f1fb1160fc7a34683f1783120fc7ffc703f3b6f140fc2504603f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d18b409eb462df65ad199819ab4615ca4ad184e69cb4611da52d186f498b4613d242d186229f34613725cd1996e9b34610320ca8a668c2004e9a30a612a68c7e84c9a30c812268c338cf1a30ae32c68c21ccc1a168d18600923463d1a70d185a4943462e9209e8b068c2c1481a3168d3fa8ce2bcbea3346d37a8c26b49ea33dc33ba8c37a4aea31f9f33a8c2ee48ea309b93da8c2934b6a30c5f35a8c5a3c96a31ebd20485cd46160a5351860398d463d2e435184f79f546186e5d518b4f9b546635a4d5195e69d546d2a2555184a2995467bba45519c579e546121659518bb58f70ad2a30b0524a8c7a34e2a328ed28a8c8f1cc2a3430120a8c2914fca35c8104e6579467cda6e5192b6939465bea76518581959462d1a665185c191946197a7a518b5e94942b4a3168d3528c2e0c94a327cf3928c2af4a4a32893052658946160a4251859a9f146ba425c51871c9b1462f0a4c51bdd09d14614d2545184dc99146177244518f5c9e146f722585185b09a1462f624851bbc89c14610e250518738981463e1e405184a79fe4614c25f918fd09be4658024f91a30885cbaef234d912bc8c2c7ccf230a8f23c8d8244113d7b918bd896e4618e26b9184b892e46159e739185c794e4614c263918fd090e4658027d91873197646107e6d918ff1969829b2308013ac8c2e0cab23411132c8d0a448b230c4f3cc8c7b9cb323170f34c8c393c93230a6138c8c7e84a3235a1130c8c363c83230c813f48c370cbd230afd3748c5cc49d2309633b48c2d8cad231f633348c358c8d2317633d48c238cb5230ad33548c27cc95230b533948c250ca5230b993148c301413b1429184009f246c9225c9184e79b24614c24c918fd09d246167e5491b30883202c92308012248c2984f1231fa12c48c3204d1230a632448c398ce1231fe32848d9984c12309bd2048c2004fe2317b12f88c5a34de230b832788c2ffcee2317ff2b88c7ffcce230a612388c7e84f6231fd12d88c3204d6230a632588c2d8ce6230e632988c5d8cc62317532188c22ccfa2309b32e88c31ccda2317732688c27ccea23256d2a88c380cca230b032288c2eb4f2230c1d2c88c7f34d223082d2488c20d4e2230e592888c5f0cc2231709047a5044610027e11843d9784614f66e118530938463f4276118640958463ff666118531918463fa27a118b988d582b42308013508c5a3494230b833908c2ffca4231fff3108c298484231fa13e08c3204b8230a633608c258c98230b633a08c7d8ca8230e633208c358c882317633c08c238cb0231fe33408c5d4c902316d33808c31cca02317733008c2fcc80230c933ff0c2b4cbfc30d3337f0c2dcc9fc30d133bf0c38ccafc309f333f0c2d4c8fc31ee53df0d9984b7c363e135f0c28f497c30e3d39f0c2e34a7c31f8d1fbf58f8681c243e184059f78618b65de1841e9b7865dba4de1862e9d7864ada55e1b8f09978695c245e18b4c9e7863f6e59e1865b9a786156e49e1857e8d032e3c3170528f0d3b84c3c3170f20f0c2e64fdc30d8f2f70c2bf4ddc3173104ec53b86170676e184de95b863ef266e18bbc91b861c067ae184a196b863f6e6ae18f7e82ada95c30d853970c2e0ca5c36ce13170c32f485c309bd3e70c250cb9c30c050b875b3862f624ce18b469d386170654e185ff993861c0644e185819e386175a58e18f919a386183a48e184a19c386105a50e18fe198386ef427e80a070c2e0cfec317832fb0c292cdec3089b27b0c276ceec309c32bb0c2c8ccec3094323b0d9984f6c3256d2db0d2984d6c31f0525b0c2a14e6c30a5129b0c3144c6c317b121b0c5a34fac31e8d2eb0c2ffcdac30cbd26b0c380ceac30b032ab0c2df4cac30bad22b0c3074f2c308dd2cb0c3734d2c30bcd24b0c2734e2c31fc328b0c3374c2c31f7520b0cc5d4fcc308f12f30c37d4dcc31ff52730c2624ecc309952b30c24c4119d66618f9f919861b9e7a618727969862e626a618fe887ac294c3256d3930c32f4a4c317b13130c7ec484c3168d3e30c7a34b8c30bff3630c380c98c30b033a30c2df4a8c30bad3230c307488c30dcd3c30c20b4b0c309cd3430c337490c331753830c3034a0c30e093030c242480c308f13fd0dde84bf431f7937d0c5c3c9f430afd06c75de861b0a57a1840299e862f3247a1842c85c3af74308012dd0c2c14d743168d25d0db484e7430d6129d0c30dcc7430b3721d0c2d84fb4328bf2ed0d7284db4317b526d0c7cdceb4308372ad0c2984cb431fa122d0c7df4f3430da32cd0c3204d3432df524d0c298ce343096328d0c7d8cc3430ce320d0c398cfd430d632f50c238cdd430ae32750c5dcced430ad32b50c2d4ccd4308732350c380cf54309bd2d50c5af4d5430cd72550c2e64e5430a4d2950c5ae4c5431fad2150c2b5cf9430c050f6c5728610026ca18582932862d1a74a1945f952862f6a64a18f9b91286106e78a18530962863f4268a19c9f92286190270a18b5e9428614c660a185b1902863ec67f21938697c861cc66f218bb193c8611c67721841695c862ea667218bb991c8613e67b2185a996c864ada6b21870192c8615fa73218bcc94c8615ae63218b5c90c8619ae7d218fe882962ba4308f730905b4861ac216d6a690c202cea430a4b2f4055486160a65218f469148618b67921852d96486870269218405924861416712185c294486645e5040b090d3884fb8141218bf09f88618223d4caf10c5d6411516e21976e8e42a9c430b053b10c301cac431e973310c27bc8c4331ad3d10c3584b4430c373510c2fa494430de93910caf34a4433dbd3110db08484430a453e10d7a04b8435c812b405b086160a4c218f469d0862f06542186f499086579a442185b09e0862d3e5821a1809a086478e482199799c086139a5021ba809808613864021844d9ff0619365fc185c29bf0610164fc185059df0616d657c1848d99f0618b647c18fa59ef0612d65bc18fee9af06107a4bc185519cf062dba53c1903c98f06111a43c1870a8aefafb830c012ee0c7a34db83178326e0d1304eb83) (ReplayFast.packedGroup 6 0x90b3864c2a6ca19309cd3064c357481932c5b041e5fd2618025f498fd89bd26160a4f49b9c49dd261c72574984a299d26177247498f5c9ed2613725b4998f69ad264a664b499eee9cd2612165349870598d262ed64349b5249f52618825d4985209b5262fc24d4986089d5261af65549847d99526180e45498f439e526170e5949853d9a52610f649499b0e9c5262eea514986da98526137a41498fe89f92655725e4985d89b92615fa4e498ff19d9261c26564987319992615c646498b799e92615e65a4992b68380ad493301b2524c8204e4932eaf2924cbb74c49360492124c2b9cf8930af72e24c5e0cd89338af2624c3374e8933dc32a24ce42cc89309c32224c276cf093080b2c24c246cd0930c8d2424c37d4e0932c8b2824cce2c2d3d60498600901263d1a7f89866297e26138a6f8986e293e262f9e778984f795e26163e6789844f91e2611de7b8986db96e2611ca6b898b4c92e2663e60d6eb9c4c3004a7131e8d31c4d6424871361093ec4c3314bb1309c536c4c37149b130bc53ac4c33ecab1317cf32c4c27bc8b130b1f3cc4c3604b313084134c4c3534931308cd38c4de104a3134cb130c4d3424831308e53f44c35bcbd130b053744c5e0c9d1308513b44d3c24ad135e813344cf7748d13301b3d44c8204b513090b3544cbabc95132edd3944c5a2ca5130acb3144c5b6c851308ef3e44c36dcb9130ae13644c5a6499130be93a44c37a4a9132be33244cc7cc89130ca93c44caebcb113089f3444c2a8c91130d833844c270ca1130b593044c276c81132c5d3f84c202cbe1333753784c2eac11894f098bc19dc261496570986a599c26101647098b859ec2618b65b098fed9ac263fba4b09976e9cc26138653098b6e98c261b6e4309bae89f42611de5d098b4c9b42663e6089ea684c2dacea13176b2a84c202cca13090b2284c292cf2135e811eee56426180269098f469242616927109855d9442699622a8cb084c300482131fb13f04c7a34bc1317833704cc6b49c132bcd3b04defc4ac1325333304cf7748c13090b3d04c2aacb413176b3504c5b6c941317bb3904cc06ca41320813104ce2bc84133dc33e04cf604b813346d3604cbabc981335a33a04c3374a813096d3204cbb7488130de93c04c7ba4b01309c33404ce42c901316c13804c276ca0132c5d3004c35048013080b3ff8c7c84bfe3091b37f8c32349fe30df53bf8c2e24afe317f733f8c28e48fe30af716455efc62f766a30adf8c7a34d7e3178325f8c2a2ce7e3168b29f8c202cc7e3090b21f8c226cfbe309db2ef8c396cdbe332ad04e1537c6160a75f184d6957c664b665f185fd917c660d679f18b4c967c6150a69f1996e927c6170a322eb8f8c2004a3e3168d30f8c5e8483e367713f78c3314bde30ac53778c5b149de31ec53b78c23ecade317c73378c285c8de331ad3d78da8c4b5e34af13578dbf4499e14af1859a9cbc6481e52f195e698bc689e242f185f49f3c61bd25cf19ede9b3c6e9e24cf185b0825bae9e30b052a78c7a34c9e358210bc1513c6160a78f185dc963c63d7268f184dc923c63e3e70f185a7943c6191e60f18677903c6137a7f718fe897dc615fa6f718b9893dc63faa7771849a95dc6728608b2b3b8c5d1c80e1477186b08391af6e31e8d2db8c23b4d6e30b6d25b8c2b94e6e34d010fee54dc610026371858290dc62d1a7d718f46975c617066d718bc1935c64a6675719eee955c6121665718bb5915c61536797186b0965c616c269718530925c63f4271718723945c6184e61718640905c66f5a7e718572979c62dca6e718531939c616c676718671959c6101666718512919c61cc67a718bb1969c615c66a7184ed929c6139a72718ff1949c613e662718439909c613867c7184d6971c611da6c718591931c6149a747186f4951c62e4e647184a1911c61c72787185dc961c63d72687184dc921c6116a707186de941c6ccc26071a0488231a80e30c013fd8c7ec4bf63625137d8d1ac49f630e393bd8d66c4af630c4133d8c29048f6317e13dd8c3044b76331ad35d8c7a3497630d6139d8c2d84a7630ab931d8c24e4876317393ed8c7aecbb6316fb36d8c2e1c9b630a7b3ad8c21ecab630de932d8ccc0c8b6326933cd8c5ea4739559b1a6589a6c6b56249b1a8d89c6c6b9626a30a8d8cc06cc3630b6120d8c3584fd636eb12f58da3442ecd6eb18f4693ac6715e76b1b7e895ac616da66b186f482f5a8d6368b13d58daac4b5630b6131185aac6b1624ab185b09cac6996252b1ae5898ac6d46242b1b7e89f2c6116a0a9eae58da344d9630d610bb3532c6139674b1a6908c7b2a96317b13258c2e0c89631fff3c58c39d43dc958b1845a87fead1630b612458d88c4e16340b12858c35ecc1630c073798502c69e627f318ff397cc63d2e6f3186b09a0c29e6317b13b98c5a34ae6317833398d28c48e636a313d98c94ccb663301b3598c8204966338af3998dbf44a663083d3198cbb74866309ad3e98c3374ba630c2f3698c7e7c9a63169f3a98c2f5caa630bb73298c31748a63390b3c98c270cb2633f7d3498cb17492630a633898c2d8ca2630ce33098c5a2482630e633f18c5d8cbc630ae33718c294c9c630d133b18c21ccac6308f13318c29348c6308f93d18c3444b46316c9058c5a8c6ffa20b04a518c29a4e46373512918c23dcd06162318600908c63d1a7c3184e2970c619f66c3186b7930c62dca743185b5950c62ed664318405910c6121678318525960c6bd02363cb418c2c1490637bd13818c7aeca06317673018c2f5c80636fd13fe8c2914bfa309453e105bf464a664fd19eee9df46715e57d1848599f467f1e47d18bb5893aaf7a30b052de8de744d7a31f8925e8c2124e7a30a4529e8c2514c7a35dd121e8c2aecfba3232d1a66577463f626dd18bdd93746b8420e08bae8c5e0caba30c5b32e8c2b6c8ba33f730fee5e746180259d18fd89a746160a49d18f469c7467bba51d198f698746121641d187059fb4615965ed18bb59bb4615364ed1b4689db4699a256d18bf099b461822)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d598600935663f627559858295566d4b26559bc2c915661c82795984a0965663d8e69598be392566194e715985339456615e2615984f8905661c8e7e59861397966ad026e598f4c93966c8b276599e209596663e666599061919661ace7a5986dc96966518608c6b52cc300494b30c41392cc2904a4b30d7b312cc23ec84b30c073e2cc7a1cb8b31ebb362cc5bec98b332dd3a2cc7a64a8b34459322ccc96cf19144599d0f82feaf0b3301b2c2cc8204d0b32eaf242cc20f4e0b32edd282cc3574c0b3090f202cc5fdcff330af72fccc23dc9f316f999df18944a9f3376993bccc7bdcaf33699933ccd56648f3338af3dccc26b4b733390b35ccd8e6497331fd739ccc7cdca73328d3041b58e66db3243998f9f9f6663fbe5d998b9a8badadb330df726ccccabceb3328d30fdb556662ece65998f8b9166611ce79998bab966663d3232aeb4ccc2c1493330db938ccd7a64a33338af30ccc5d9c83331f173f4cdea6411cd5e998f469ba6612da4e9986be85a0aed330dd72b4cc35bccd3308ef234cc36dcf5331e991d0f56a6618026a998f4692a66be327299866294a66138a629986e290a6619f67c998fe3972662f9e6c9984f793266163e749986eb952669a1264998f4c9126611ca789986b79626691326899a78497a029133301b384cc8204a1332eaf304ccbb74813308ef3f8cce87c1b6d5f1985739bc663d1a4f198bc19dc66b7e25719a2b499c66135a4719a4e49ec66c8325b19bc8c9ac66f7e24b199eee9cc66121653198bb598c662f764319980d9f46641025d1986b69b46619ba4d19841e9d46611ca551984e1994661c2a451990118276af2330c012c8cc7ec4d2330b05248cc5b44e2331ed1288cc7b1cc23317c7208cc329cfc330a672f0cc7a04dc331781270cc391cec330d672b0cc32e4cc337a19230cc2114ad917a198f469686610a26a199eee92866121672198555948662ed662198670908662e4e7c1986da9706615ca6c19bdb8930664ec674198bb695066b3922366b20cc5e0c883366e93c0cc270cb03309db340cc7f6c9033080b380cc5c2ca0330bab300cc246c80330c5b3ff4c352cbfd31fdd37f4cbb749fd30add3bf4ce42cafd379e933f4df7a48fd31ec73df4c5f1cb7d30ca735f4c299c97d30e4739f4c359ca7d30c2731f4c351c87d332af06935f7a63f625de985829b7a6bdd24de9962e9d7a6191a55e985c4997a6118a45e98bfb886eaf3d30d7b2cf4c23ecd3d30c0724f4c7a1ce3d31ebb28f4c2e1cc3d316fb20f4c36ecfdd332af05fd57ba6160a6ee98fc493ba6109276e9b51895ba6fc523c40b374c2c148dd30cdd3d74c7f74b5d30c5b3574c202c95d30a4b3974c38eca5d347693174d83a485d31f893e74c2124b9d30a453674da8c499d332dd3a74c35eca9d308fb3274c301c89d31e873c74c7aecb1d30b873474cb73c91d316fb3874c5a64a1d332af1e20583a6547a40e990409fda61af65f69847d9bda6180e4f698f439dda62df657698ffd99da62e6a4df0a3b4c7ec4f6d30b052db4c7b1cd6d317c725b4c329ce6d30a6729b4c2bc4c6d309f121b4c391cfad30d672eb4c309cdad31e9926b4cc7ccead34ca92ab4cf104cad30845192d515a62d1a79698f46965a62f066969b314925a6ae5271698485945a6153661698b6d905a6ad027e6984e6979a61b9a6e6986ae939a6107a7669862d959a614b6666984ad919a610167a698505969a61a166a6986f5929a613b67269871d949a63dd662698fd5909a62e367c6984e1971a6db526c69b4d4931a61b06746984c1951a61bfa64698656911a6c7527869b518961a63d8e68698be3921a6194e70698533941a61c8e60698613901a62e4e7fa9856397ea63d326fa9845c93ea6136a77a993b195ea63fc667a9850991ea61cc67ba9847196ea62f666ba98bc992ea6149a73a99df194ea62d520d68b1d4c300487531fb13ed4c5f84bb530c110f8a5b6a6160a4da98bc19d6a6191a55a98f51996a6118a45a998ef9e6a611f659a98be388202d3530c0124d4c7ec4e3530b0528d4c7e24c353084920d4c2114fd530a452f54d32a4dd536a312754c5f84ed530c112b54c35eccd5308fb2354c301cf5531e872d54c7aecd5530b872554ccb74e55316fb2954c2254c5531e992154ccabcf9530d0d2e54cf104d95316dd1ca0532a63d8e74a98be3952a6194e64a98533912a61c8e78a986b3962a6184e68a98f4c922a6197270a985da942a663e660a98693902a63fea7f298b6e97ca613466f2985be93ca646ce772993b185c9aae530b053394c7a348e5317833d94c252cb6530e5b3594c2f6c96533ddd3994c7f74a653083d3194cbb74865309c33e94c7e24ba5308493694c5b749a530d5d3a94cf104aa53390b3294c27348a535dc93c94df8a4b2535e813494c7b1c925317c73894c329ca2530a673094c359c825331f306135f8a61af65e29847d9b8a6180e4e298f439d8a6170e562998f985beacc530c012314c7a34f45317832d14c2144d45340292514c242ce453094b2914c2c6cc4530e5b2114c2f6cf8533ddd2e14c7f74d853083d2614c270ce8530aa32a14c3574c8531f0d2214c2734f0530e152c14c226cd053080b2414c2dace05308e52814c5b94c0530ca139e4500a618027fc98f4697f2610a26fc986b593f262ed677c9854d95f26ad0267c984e691f26144a7bc993b796f262dca6bc9865092f268b9273c9867094f262d0263c98f4097a0287930a693ee4c5d1cfe915dc98bc19b72611364dc9854d9d726101655c9848599726eba23eeaa2e4de324174979c984de9b922b3930afd34e4c30e4158d49c98bc19c7269d9251c984e19872613b641c985ed9fb2610165ec984859bb2618b63d3ca764c3374ed9309fd3a6455b262f0666c9a96491b2613867ac9866e96b263fba6ac9862d92b26101672c984558e96aa5930ddb3164c282c85930cab1d2d5f3263d1a5cc986569b3264ede4cc9a0c082c52e9931fdd2a64c8a0c130564c98b6e913263fea39d8bc64c7a34b19317833464cf7749193) (ReplayFast.packedGroup 6 0x17753b22c5a24ac8b09053322c23c48c8b17f53d22c268cb48b0bd13522c2be4948b1f093922c3844a48b0b7d3122c3204848b0b31069a5f11610025c458b469b11611724c4593b19d1163fc654458509991161cc6444584719e11614c658458bd99a1162f26484584199c11677c6504585269811616d2404586b49fe16114a5f858f549be1648260a64a7c2c3004ef0b1fb12bc2c7a34cf0b0b4923c2c7d24f70b0abb2dc2c7e04d70b208d25c2d7a04e70b0da529c2dafe4c70b08b921c2c7c5cfb0b27632ec2c7fd4db0b3aa926c2c2234eb0b0a552ac2c5e54cb0b0e0922c2c2a44f30b08152cc2c3054d30b168924c2c98d4e30b1f1904735461615ce61858fd8906163d1a7e858bc197a16f3f26e8584e193a16164676858b6e95a16114666858b5191a1615467a85b24296a163d326a859c8592a162f767285846b94a163eba6285976e90a16d4627c85befc9721687026c859bb99321618b674858678952167056316cb242c5eec890b1e8d3c42da8c4b10b7df93442c5a24910b69053842c2734a10b089b3042d7204810b080b3f82c2de4be0b091b3782c316c9e0b0adb3b82c2234ae0b083d3382c7a0c8e0b17753d82c3174b60b1f3d3582c2fdc960b0df73982c2e0ca60b30933182c830c860b09433e82c9d8cba0b1e853682c7f0c9a0b0bf33a82c5fccaa0b0e633282c358c8a0b0a633c82c244cb20b0be31f665a416160a49058f469c4161aba5105841e9841618b64105852d9f8161cb65e0584ad9b81610164e0585059d8161216560586859981619d646058f759e8162db65a058fd59a8162e364a0585f29c8163d065205846298816111a420585569f016195a5c05843e9b01616f24c058bba9d0166ee654058f8a9901614224405b8029e01615be580586c79a016106e4805845c8d48ae00b17b12802d4fe4c00b6bf92002c263cfff317392ffcc7f44dff3276327fcc7f8ceff308132bfcc398ccff30d6323fcc244cf7f317132dfcc7c2411e16bf995f192fe64b6e73f99df18b2baa7f31fd731fcc335c87f3173912855f7e63f625df98f469b7e640f24df9ab409d7e6139a55f98704997e61aba45f998ae8eaa2f3f31e8d2cfcc276cd3f30bdb24fcc202ce3f3090b28fcc316cc3f30a9b1d17507e6160a7ef9842297be6161a6ef98fee93be65a3a3174bb7cc3004adf30b05337cc5a348df31e8d3d7cc5e0cb5f30d43357cc5d7495f30cf5397cd4b64a5f3362d317cc20f485f30c5b3e7cc296cb9f30e5b367cc256c99f3080b3a7cc282ca9f3090b327cc342c89f31ff33c7cc292cb1f3082b347cc26ac91f30ceb387cc226ca1f30d9b307cc262c81f30b4b3fbcc332cbef3092b37bcc29ac9ef31eeb3bbcc30ecaef3168b33bcc306c8ef31fab3dbcc5c6cb6f346b935bcd2ae496f30ccd39bcc26b4a6f30e4d31bcd71e486f31f893ebcc2914baf30b0d36bcd7a049af30d233abcc7b1caaf317c732bcc329c8af30a673cbcc7a04b2f30c2734bcc349492f3784138bcc2f94a2f30a9530bcc2b7482f339d93f3cc391cbcf31e99373cc22e49cf31fb53b3cc7ef4acf31727333cc231c8cf327633d3cc7f8cb4f30a13353cc398c94f308e3393cc5ecca4f31793313ccef8c84f30a4d3e3cc272416d15c7985829b1e6111a4c79a23c9d1e6188a54798691991e615061fb4a23cc3004f0f31fb12c3cc2c14d0f35db9243cc7a04e0f31781283cc2bc4c0f309f1203cdbee4ff730b792fdcc2e14605d6fb9858293ee610a277b9869195ee6118a67b9869291ee6192a7bb9864896ee6a7726bb98fda92ee63f7a73b984548e88aa773085131dcc2b8487730de93edcc5ea41a095db986009b6e63f624db985829d6e66f4e55b98691996e6118a45b985c49e6e61c1259b9bf5c9a6e61a8249b986929c6e6f08251b985f2986e6172a41b997109dae2fd730c012f5cc5c44dd730c95275cc5f04151176b984d295ae619da66b98434834128d730c013d5cc7a34b57309c5355cc2f14f0814ab98f469cae6b97252b98f6398ae63fce42b9af409f2e6897209ccae5cc2b9cd9731e8d265cc2734e97344b92a5cd7a04c9730a67345c512e62e8e78b99bd3962e65d820d22b45cc300491730b05385cc7a34a1730851305cc2914817309453f9cd7a04be730d23379cc329c9e731e813b9cc5e04ae730c27339cc7cf48e730c7d3d9cc2ab4b67317bd359cc2b84967308c7399cc359ca6730be9319cc5ce486730e473e9cca30cba731fed17e15b4e618024d398fd89d4e6160a55398f46994e62f06453984289e4e687925939aa6c9a4e61a86493986e19c4e62eba5139867a984e64a664139841e9f8e63f125e3984249b8e6108a4e3985229d8e6128a5639862d998e614b64639872d9e8e612b65a3984059a8e614164a3984859c8e61a1652398525988e61056423984559f0e619d65c39870d9b0e611364c3984c59d0e6199654398495990e614d644398f759e0e6187658398b459a0e62ed648398b8d9c0e61a4650398f86980e6a5b2403987049ff661c825fd984a09bf662da24fd98f689df663d8e57d9865399f6614ce47d98f409ef662f025bd987239af6619c24bd9845c9cf66d5b253d9861398f66f3b243d984e69f76618fa5dd98bde9b766118e4dd986b39d7663d6a55d99461997663fda45d9967185c9af3b31e8d2cecc3934d3b3172724ecc2ad4e3b376d928ecc359cc3b31fed20eccb38cfdb330f32f6cc2b1cddb317d9276cc7db4107176d9842895b663f7a66d9845491b661a4a7ad9864a96b6674460c90b56cd0b6495b30ae5396cc2a941c1952d9860098b6682421fb0a16cc3004f9b31fb12e6cc7a34d9b30e09266cdf324e9b30e4104e655366160a64d9ad4c913661c7278d984a296366188a68d99eee92366121670d98b45943662ed660d9854d903662eb67f598b6d97d66dab26f59b5ac93d66b6b277598bdd95d662e8e6759980d91d6641027b59b1ac820f2b6b30ae733145ad6618024b598f469cd66138a535986e282392c6b31e8d21acc5e0cfab30d6d2eacc3374ea31))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x605584fe901563fba7f95872d97e5612166f958b6d93e56f72a7795b9ca95e561bee6795872a91e565d6e3306bdcac2c14b72b178535cac2ee4972b0db93cb25ce56160a5395853498e568702439585c28f31afb2b08012ecac3004db2b0b0526cac5a34eb2b1e8d2acac5e0ccb2b09c322cac276cf32b0ddb2ccaccbccd32b080b24cac282ce32b0bab28cac316cc32b0adb20cac32acfd2b0dab2f4ac7f74dd2b2edd274ac25b4ed2b3eb72b4ad4254cd2b0adf234ac5edcf52b1fd72d4ac9d8cd52b0bb9254ac7f8ce52b0813294ac37a4c52b1ee9214ac398cf92b0d632e4ac2324d92b16c1264ac298ce92b17b32a4ac5b8cc92b0d41224ac2934f12b0c212c4ac7f14d12b0c81244ac2444e12b17d1046054256160a6095872a902564b6e7f15906197c56660e6f15946193c561772771585d895c561b62671586c791c563dd27b158f4196c56b5ca6b15851892c5616b2731586ac94c562d126315846290c5618720d04be8ac5e0cba2b4d1514b15b456eca20d02a68ac3374b6c9751584828d8e2aa2b1f3f328ac96dc3fbd45158fd89e456160a59158bc19a4565b9e4915856e9c4563fba5115862d984561cb6411584ad9f85610165e1584859b8561a164e1585259d85613b65615860d998562e36461584e19e8563fea5a159d549a8561c124a1584828e1eae42b0af7210a548563e3e6215939b8323a842b16f73ff25f05612265c1586899b05616264c1587319d0562ec654158571990562ee644158fd99e0561be658159eb688f0ad02b16dd240ac7fd4e02b1fdd280ac5e54c02b0c5b200ac202c1bd57fe5847b9df92bfcb173137f2c7f8c9fcb3bc104ec5df962f0657e5b5b299f96caca47e5adf29ef962dba5b64adf2c5fdcd7cb53e525f2c7c5c87c973e5844883822a7cb45e531f2c245c87cb75e50fda5f7962f065de5848d9b79618b64de59bf682232ebcb1e8d2af2c206ccbcb33df060d517961caa79e58573967962f7669e58f4692796d46271e5abb29479657c661e592499079689ca7ee5a97297b9663e66ee5906193b963e7e76e593b195b961c7266e5a45291b961aba7ae59db282732b5cb08013572c5ec495cb17d13972c2f4485c952e584ff98b96157221b6a172c23c4f9cb09132e72c344cd9cb0e632672c5d8ce9cb0de32a72c2d8cc9cb380d0640513962d1a78e5b072963963f1a68e584ff92396166e70e5865c943963fda2876b072d7d9481cb1f373fb2dafe43e7d5f659eb69bd96595e4f6584b29dd96476e3306abb2c5a64cecb7b651bb151d962f8a1eacbdb2c7d74116d5b65985687f72d6cb0c0325b2c5fdce6cb1ef729b2c2c14c6cb178321b2d2e94facb0e392eb2c5e14dacb0db926b2c2ee4eacb08832ab2de594cacb09c322b2c2b9cf3f1796585c19659616466965add292596a8ca7165859b945963fae6165866b90596106e7e65872a979963fa26e65a9fc939962e4a766585d8959962d3266658542919963fc67a6584099699614266a658731929961ac672658471949962de662658b49909963ea67c6584199719612866c65843293196177a74658fe297092a8cb1e993232d219488cb0b3f3c32c2b7cb0cb2eb73432c27b4595d486592859c19617be506584c7981964ec640658ff19fe9614265fa587319be9611c64fa585319de962f6657a58bc999e9677c647a586b49ee9660260b68add2c5b74d74b1ff5377c52e96160a73a58b4694e96170663a58bc190e962ffe7da5bd92976961c7a6da5849e936963d0e75a584ab95696171a65a58fc691696108679a5859f96696d46269a5bcfc92696138671a5a95294696152a61a58b6e906963fea7ea5befc97a962d126ea5848293a96ddf276a586fe95a96139e66a58b9891a9661e67aa58ff196a961cc66aa58b5992a96176672a58bfa838d2a54b0bdf3152c3954854b5ca53e52c7a645b755ca585ff9b296166e4ca5a4529d2963eba54a584bb992962d3244a597499e296103a58a586399a2965e860a72a452c7a34e14b083d2852c316cc14b0a5b2052c202cfe4b0a0b2f92c33acde4b089b2792c262cee4b1eeb2b92c30ecce4b0be52392d309413997b258f4696c962f066b25a8c292c963fba7325862d94c9614b66325872d90c9612b67d2584059749614166d258485934961a1675258525954961cd665258675914961bd67925844d9649613b66925871d92496131671258495944963dd6612584cd9049618767e258b459789617966e258b6d938963f5676258b8d9589613866625859191896b78a7a258f4c9689615ce6a2584e6928961aba7225ac12948962f766225af409089617ca7c25a6128235ab84b08253612c5f241cb14c258f469d096870254259bb9990964bbe44258b569e09615ea0b14ac12c2c14d04b0a952412c7fd4e04b63452812ceaa4c04b7df92012d7a04ff8b09052fe2c2234df8b08c527e2c268cef8b17032be2cd1c4cf8b17e523e2c7ab4f78b25df046b56f1617ee6bc58fd892f16160a73c58f4694f169f0a63c584e690f161b9a7dc586ae97716f88a6dc5b8629371661e675c5b36295716152a65c59e39917162f8a79c5b1d496716bd0269c585f292716162a71c5857a94716121a61c5870490716120a7ec584d197b16118a6ec58b8193b161bfa76c58f5695b164bbe0ad6b362c9d8c8d8b63453d62c5ce4b58b5e813562d8b14958b1fd73962cddcca58b0d2904c758b16160a42c58ffa9f31675525cc584469b316fbf24cc584829d316134654c58462993162e0644c586fe9e31668e258c5856b9a3162fca48c59c1587ab2e18b168d2862c2e0cc18b1fe32062c204cfe8b20c32fa2c398cde8b0d6327a2c298cee8b09132ba2c5accce8b0bb323a2c5eccf68b16f32da2c5c4cd68b0a4d25a2c250ce68b08a529a2dd514c68b0c0121a2c7ec4fa8b1fe12ea2c3044da8b0b8126a2c9a4417f575458f46955162f066545af4091516a28a79458651965163fea69458f41925163fae714585568ddcaa28b080130a2c5ec4828b0b053f22c5ffcbc8b088d3722df7e49c8b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b2ac6c7fcccb1b0bcb22c6c5dac4cd5798d85a29a8c2b31b3af334c6c37a4931b3dbd3a785c636135a6bf4a8c6c2c14c31b09f920c6c33d471197e8d8bae8cf72bd1b0a2504e65ba362d1a4e8dbe469da36ba1a568d92b699a361b46468d8b799ea3613e65a8d97319aa361cc64a8d8bb19ca3616d2528d845998a363f66428d98f183752f91b08012e46c5a34d91b0b832646c5af4e91b09bd2a46c32f4c91b0a4d2246c5eccf11b1fb32c46c21ccd11b0e632446c5d8ce11b0ae32846c378cc11b0a932046c264cfe1b16d32f86c22ccde1b17732786c27ccee1b0ce32b86c35a4ce1b0b692386c95b4f61b09432d86d0434d61b0d032586c7c8ce61b0a012986c3884c61b0d852186c20a4fa1b0c190728574362d1a6d0d8581934362ee6750d8fb99543619e6650d8731914361ac6790d8471964362f66690d8659924362f26710d8526944361baa610d871682da2821b08013f06d3834bc1b0c813706c2d0417a94e0d84009d8362d1a560d8fa0998361c5a326ca306c2a6cf41b31812d06c242cd41b094b2f4052836a86a6d38b906c23dca41b7c0d0587588362d1a420d8be68bfdaf81b090f2a06570362ffe6c0d8fff9303617a2740d8be88865aa81b0af73206c2fdc881b08d73c06c9d8cb01b1fe33406c384c901b23673806c398ca01b0ae33006c5ecc801b16f33ffac2bccbfeb2f6d37fac95b4eca14ff58fd89dfd6160a57f58b5c99fd62df247f584629efd611325bf585029cf92d7eb17b125fac2c14e7eb0b8329facaf34c7eb23c721fac38e4fbeb09b92efac7ae4dbeb7e7526fade5d4ebeb51f52afac7ee4cbeb087922fac5cbcf3eb094f2cfac29bcd3eb30f324fac5cc4e3eb0afd37f2547d6d9ea61f58587907d62d1a7ef5b87a97bd61b1e6ef584de93bd63fa276f585d895bd63fc666f5870991bd61cc67af5857196bd63e666af58bd992bd62de672f5857994bd615aa62f5852690bd64ada7cf58581973d63f9a2736b67ac5a3499eb0b833a7ac28f4a9eb0d3d327ac2cfc89eb0c4f3c7ad29d4b1eb2763347ac7f4491eb17051f9b5c3d62d1a50f585c1983d64ec640f58ff19fdd610265f7587099bdd61cc64f7586b19ddd615c6577586a999dd62f6647758b799edd63ea65b7585799add6149a4b7592b69cdd6aaea5375857e98dd63efa43758bcc9f5d62e1e5d7584a19b5d6137a4d758fe89d5d63ef20c58aabac5a34caeb0d0322bac5f341c0579758400965d62d1a69758562925d63d8a5214b8bac7fd4a2eb0aa530bada05482eb3eb904465f9d62f625e7585c19b9d618ea4e75853a9d9d6107e5675843f999d6159e467585c79e9d661e65a758fe89a9d6137a26cea53ac5a34e4eb0b83293ac38f4c4eb0d3d213ac2cfcf8eb09cf2e3ad7f944ec56c758b4c931d63d32747584c2951d6150a64758b42911d62dee78758bdd961d62e8e6875ac9a921d63f6270758582941d63d1a60758bc1901d6635a7fb5b51897ed6f3f26fb5ac5a93ed6138677b5859195ed6f6ca67b5841e91ed618b67bb5852d96ed61cb66bb584ad92ed6101673b5850594ed6121663b5868590ed63fe67db58525976d62e966db58735936d619d675b5844d956d63eb665b58f75916d62ed679b58b8d966d6139a69b586e6926d6144a71b5bd5a946d677b261b5aa90906d619ca7eb58bc297ad63d726eb5a8c093ad63ffa76b5857a95ad6121a66b5add291ad6577e0e08bd5ac5a34b56b0b83355ac30dc956b0b37395ac20dca56b1f37315ac275c856b16d73e5ac9d8cb96b1fe3365ac384c996b0e633a5ac2b8ca96b17b3325ac5bcc896b0af33c5acc0fc149958b58fd89a2d63d1a48b58bae9c2d619ea50b5841e982d618b640b5852d9fcd61cb65f3584ad9bcd610164f3585059dcd612165735868599cd63fe6473585259ecd619d65b35844d9acd63dd64b358bb59ccd62e36533584e698cd6111a433585129f4d6192a5d35858a9b4d6a3024d3585f29d4d619ca55358406994d677b2453587049e4d611221f56ac9ac7a34d26b08cd249adb884e26b31ad289ac316cc26b080b209ac7fccfc6b76352f1ac30dcdc6b09d7271ac5b5c8c6976358bfb958d611ee6635857b9e8d28c6b08d73d1ac2c14b46b23c7351ac7ae4946b09b9391ac2fdca46b1777311ac2c3c846b1f773e1ac9d8cb86b09bd361ac2bf4986b0e133a1ac9aa41c0554358f46990d6edf244358ba39e0d6e42a583584669a0d6199a483584d69c0d61c9a50359fc7980d6635a4035857b9ff568a2a5fd58f7b9bf5611ee77d4a7eac7a8cea2977d58bc195f56fdaa67d58b4c91f56150a7bd5b71096f5618b66bd5852d92f561cb673d5840594f56141663d5848590f5613b67dd585ad9775618366dd58b6d93756138675d5866e95756796e65d58582917563f6a79d585dc9675613fa69d58f419275683f271d586be9475671fa61d5a1c090756170a36cebf6addb54bdab0c07376ac7a1c9dab3dcf05fd5db56d46256d58bfb99b562d1a46d585ff9eb56a1aa5ad585c69ab5617be4ad5872a9cb56d9aa52d5859f98b56418642d597499f3564ec65cd5845c9e292d9ab0ab9266ac830ce9ab0db12a6ac2ec4c9ab0801226ac5ec4f1ab5ae52c6ac5f44d1ab1e89246ac38c4e1ab2f63064054356180260d58f46903562f067f55a42a97d561c726f55ae2a93d561386775584ed95d561bb66755997991d5610167b55850596d5611966b55862d92d561ab67355856d94d56195663558fee90d565dba7d5584b697556dcaa6d55872a935564b6e755598f9955565b6e65559983915561bd279558f74965562d82695586a092556195271558f9094556aa2a61558f419055612727e5586ac9795618720cceb72ac2ae49cab0c013b2ac7f7cacab2db7332ac7a0c8cab1fd73d2ac35f4b4ab0de9352ac7ba494ab0939392ac5b04a4ab0d59312ac233c84ab0d413e2ac7c8418715c55866e9b1563fba4c55872d9d156121654558b6d99156e72a4455ac2a9e15611721fd6ac2ac3954d0ab08b9198352156fa2a7055beca9415619ba) (ReplayFast.packedGroup 6 0x429d9c859f2761a825c9d86789b2762e224c9da1c09d276f7da549d853f9927612fe449d87039e2762d4e589d86cb9a276155e489d85f79c276117e509d84cf9827613be409d85b09fc76b83a5f1d86bf9bc7693924f1d859a8df3aee3b0b052b8ec2314ce3b6a311c6951c7618027b1d8bc196c762ffe6b1d842892c761bd2731dad0e94c7615c2631d865090c76a23a7d1d86bf9747663e66d1d84ef9347615ba751d8fee9547668d2651d862d91476cdda791d8405964761b36691d84ed9247619da711d86518270aa23b17ff308ed2724823b0b353f0edb874bc3b0add17e75b8762f064e1d8fee9d87618b6561d8405998761b36461d84ed9e87646260cecad0ecbde418016a1d8bc1928761756721d8fd5948761016621d86859087613b67c1d84ad8e632b83b0c01360ec2c14983b08453a0eda7b4a83b0d41320ed3fb4883b2f793c0ec7ec4b03b0b05340ec7a34903b1783380eccbcca03b0b6d300ec270c803b1fdd3ff6c2414bfdb0c5b37f6c9c8c1c114fed8fd89dfb62ffe57ed867899fb62e2247ed9fb59efb62f065bed84289afb615ba4bed8fee9cfb668d253ed862d98fb614b643ed84059f7b614165ded86c59b7b613b64ded85a59d7b6138655ed8f51997b6172245ed862a9e7b66b7259ed840a898e2d3db178324f6c5ffce3db1fa928f6c37a4c3db31f320f6c277cfddb0add2f76c7f74dddb34692776cbf64eddb0c5b2b76c7a8c5a6966ed8bff91bb63f527aed86f496bb663e66aed84ef92bb615ba2fd8b976d7884151152ed9dec90c02c5db1ef53f5c50bb618027ced8f7a973b6fd726ced925e8a23299db2fd93a76c8ee41bd154ed86a0993b65fb244ed8b5283392f1db08f72c76c2004d1db168d2476c2e0ce1db1fff2876d49b4c1db0c4d2076c28f4fedb0e3d2fb6c24f4dedb0d3d27b6c310ceedb09572bb6c21bccedb0b1f23b6c5efcf6db08ff2db6c2e34d6db1f8d25b6c7e0ce6db40ad29b6db4e4c6db17a521b6d20b4fadb0b352eb6c2cdcdadb0b3f26b6db1d4eadb0ab92ab6c9d8ccadb1fe322b6c204cf2db0a132cb6c384cd2db0e6324b6c358ce2db08e328b6c2b8cc2db1e9320b6c274cfcdb0cb32f36c36ccdcdb17932736c2bccecdb5c0d2b36c380cccdb1fd52336c2214f4db0c252d36da7d4d4db0a012536c7d04e4db0da90734549b6915a626d8bd2909b6141e5c6cbe36c20347d615c6d867b92eb2d8db0c012636dfeb4e8db0d5d2a36c34a4c8db083d2236c296cf0db0e5b2c36c282cd0db090b2436c7e2ce0db4f4d2836c2f2cc0db08312036c2b0417d17fad8f4697eb6139a6fad844d93eb6101677ad8bc595eb6165667ad86ad91eb614fa7bad97fc96eb6125208d8b5d6c2b744dd14bad85da9ceb63fee4a0ca9d6c3204c75b0e31047850eb610a22b2cbed6c2144bb5b0b9136d6c36943f294dad86009d6b63d1a55ad8428996b618b645ad852d9e6b67ad259ad84059a6b6141649ad85409c6b6113651ad84c5986b63dd641ad86489fab6139a5ead86ae82252dd5b0b052756c7a34ed5b1f5d2b56cbb74cd5b0c5b2356c296cf55b095b2d56c202cd55b0a0b2556c342ce55b0d8b2956c20acc55b0deb2156c226cf95b092b2e56c7bacd95b171b2656c2c54e95b088d2a56c2914c95b1fe92256c9ba4f15b17192c56c2b74d15b16ad04e6522b6be5a70ad8f4f942b6173e60ad8517902b6941a7f2d859a9b4e2be5b17f73796d28b49e5b16993b96c7a64ae5b09853396c2a148e5b16853d96c283cb65b16f73596c7ec4965b17833996dc4b4a65b0a793196c35e4865b08173e96c7f3cba5b1eb73696c7b5c9a5b1f5d3a96cbb74aa5b0a5b3296d10b48a5b0a0b3c96c2cd4b25b092b3496d8534925b0e290b8c5c4b63f62512d8bc1984b615ce412dad169f8b612ea5e2d85ba9b8b63dde4e2d851b9d8b618ee562da126998b65dba462da2169e8b6166a614cad16db4e4d45b0b35343a528b61572722d8573948b62dee622db7e6908b619ee582cbe16c226cb85b169b3616c202c985b170b3a16c272ca85b0b6b3216c2c2c4cd5442d862d9e0b69b1a0e5aac16c283cd05b1ff72416da8c4e05b31ad2816cebccc05b2bcd2016caa84ff9b3dbd2fe6c5da4e9e16fcd8f4693f36d39a77cdaae695f36e79a67cd8ffb91f36f39a7bcd8ba696f36126e6bcd95b792f36166a4d4cb9e6c7ec4a79b178331e6c29e4879b0e793ee6c25e4bb9b0b4336e6cc6749b9b1ed73ae6c2cd4f59955cd8fe7997363dde45cd840f9e736da7259cd859a9f032d39b0b0524e6c2114e39b0a4528e6d0d34c39b5b4d20e6dc534fd9b654d2f66c7fdcdd9b1fb12766c5e0ced9b6d392b66c25e4cd9b0b432366c36d4f59b08012d66c5ec4d59b580d2566c2ec4e59b0db12966c2744c59b17d12166c2f44f99b1fd12e66c28c4d99b088f2666d3d34e99b0a0b2a66c32acc99b0a5b2266cbb74f19b1eb72c66c980cd19b35832466c23c4e19b2f6d2866c24c4c19b0e312066c353cfe9b0c812fa6c20e4de9b0b7d16fa53d363d1a774d8b9595d3616b6674d8fac91d3619b27b4d8556829f2b69b178335a6c2b0c969b16c339a6ca974a69b5e8131a6c9c8c18b5434d859a9f536ea9a5d4d840f9b536126e4d4dbc06824faea9b714d2aa6de534ca9b1fcf22a6c7bbcd461794da4a696536d462694dbc0687cba929b780d061f5c5363dae514d851b9a8c2c29b0c0120a6c7a34fc9b0c5b2f26c396cdc9b080b2726c242cec9b1ff32b26c226ccc9b0bcb2326cef64f49b09cd2d26caa84d49b0be92526c26b4e49b17a92926c7ea4c49b224d20fa509361aba7c4d851289f32b89b17793626c36d4989b1fd13a26c26f4a89b0bb13226c7f8c889b08133c26c304cb09b0a133426c384c909b0e633826c358ca09b17633026c238c809b0ae33fc6c244cbf1b0d5337c6c5bcc9f1b1f533bc6c5fccaf1b1ed333c6c39cc8f1b0af33dc6c95b4b71b6ce106c25ae3614964b8d84a59ce361016538d848598e361396438d85b59f6361c16266aaec6c246cdb1b0b1b26c6c202ceb1b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d039d549d40e148a5503af409940e1a4645038f409e40e1a4a5903864a9a40e19224903969c900f2e2070c012881c7ec4c20717832081c3104fc070c092f01c37c4dc0754352701d9324ec07091d2b01cf644cc0728812301c2774f407089b2d01c2a6cd407080b2501c242ce40716eb2901c2f6cc4073b4129be5080e3f627c038bc19700e2d326c03b5fe9300e1aea740384069500e121a64038b7b9100e2f76780385739600e19ee68038fd89200ea86a700394409400e11366003854d9000e10167ffd848597ff62dd66ffd84a593ff617b677fd91a895ff613ba67fd85ca91ff6112a7bfd8ba396ff6e7ca08b6b5fec5bdc97fb1ff739fec5eeca7fb0cf731fed50d487fb0ae73efec5d1cbbfb0b0536feca2049bfb089b3afec2a6cabfb207932fec202c8bfb090b3cfec7e24b3fb091b34feceec493fb0bdb38fec2234a3fb0cf51c20587f63f6241fd8bc19fbf619ee5efdac7e9bbf612ea4efd86ba9dbf616ea56fd850399bf6154e46fd84cb9ebf61bde5afd8f6f9abf663e64afd8b4c9cbf618ee52fd8fae98bf6a9fa42fd8f8e9f3f651025cfd844d9b3f610164cfd86359d3f62dd656bcaa7ec2c14c9fb526d227ec20f4f1fb09451718563f6a86a68fd8576923f6100270fd8bd8943f6157260fda4de903f68e7a7f7d86d897df617626f7d8be893df617a2777d864095df61a42677d871891df611e27b7d848996df6f82a6b7d873192df613aa737d85e982992a6fb0c0131bec7ec486fb17e13ebec304411295d7d845e8250adafb0ab9335e535f6160a757d8bc1955f611ae657d86cc915f6579a797d98d6965f6fa7a697db518925f6a4da717da506945f61c72617d8bc2905f677b27e7db8c6979f6f3f26e7da63e939f61016767d862d959f6107a667d8fee919f61aba7a7d8bae969f6d97a6a7d84e1929f61936727d8551949f6fbca627d8505909f6fbf27c7d870a971f63e966c7d84b58aefa98fb1fb13a3ec292ca8fb174b323ec39ac88fb0ceb3c3ec226cb0fb0be5343edb2f490fb424d383ec2894a0fb0af5303ec24348d69407da3069fef6160a5fbdbbde9bef6da724fbd86cc8235aef7b0aed2bdec2b9ccf7b258123deca204f77b0bd72ddec2ae4d77b0bb53b5e52ef63eae73bd84738a202a77b2881046b58ef618b643bda69088202fb7b16eb2edec7bacdb7b080b26dec282ceb7b0a4b2adec346ccb7b5e811980516f68e7a79bda85e966f61ad269bda95e926f614c671bd85b1946f619c661bd8731906f62ec67ebd857197af62ee66ebd84f993af610e6433cbb5ed1cf4f57956bdb55e83002cd7b0db5235ed1cf4b5797abd93b1820dab57b276305fb5aaf6162a4abd844a9caf61b820d24a95ec2004c57b0bb1215ec36c4f97b17d12e5ec248419016cbd8f46932f6139a74bdb8c69f032a97b0993325ec5e4c897b0e633c5ec238cb17b17b3345ec5bcc917b0cf3385ec95b4927950bd84c9982f62f2640bd87319fcf611c65f3d8bd99bcf62de64f3d867990cf2ee7b17b12b9eceb3cce7b0d31261e51cf63fc67b3d870996cf61cc66b3d857192cf62f66733d8b7994cf615e6433cb19ec7d74e079433d92b69b452fa7b1e8d2e9ec2dacda7b176b269ec202cea7b090b2a9ec226cca7b0e5b229ec20f4f27b0d5d2c9ec5d74d27b76dd04e6524f61606713dad288340aa27b0801309ec2584827b0c6106405f8f63eba4ff4af1ec2fe42e316e3d97a385a329c7b0e553b1ec830cd479563d8531998f616c6463d87319e8f62ec65a3d86f1887aad47b09b53a6a528f6701a723d8f48948f61bc6623d8731908f614667c3d8499970f6a9621e94b61ecd2b42f054c3d86e8823c2e87b1e890478550f613b6643d85ed910f61016783d8485960f618b6683d854d920f64b020bdcb81ec2c14a07b0df9301ec22441931403d844d9ff7615365fdd84059bf7612164fdd87159df7618563a22abeec2004cfbb168d23eec5b24f7bb0ac92deec2934d7bb17b325eec21cce7bb0e6329eec2b8cc7bb099321eec2f4cfbbb0ce32eeec35a4dbbb0c8126eec2c84ebbb0a652aeec5b54cbbb1ed5374651776180279dd8fd8967761c1269dd8f7a92776c5da71dd8691947761a8261dd8b819dae283bb0b053f6ec2de4bdbb0c45376ec291493e14edd9df1835a2edbb17832b6ec2daccdbb176b236ec202cf5bb090b2d6ec276cd5bb0e5b1cc652b761ac216bab96ec35841c6d52dd859a98b762f6a42dd84b39f37611725cddac0685ac2d9bb1fb1266ec2c14e9bb17832a6eda8c4c9bb09c3226ed3f54118978dd9d0f87b7ab1bb0add346ec7f7491bb0c5b386ec202ca1bb0d8b306ec37ac4dd140ddac76839bafebb1e8d2faec2144debb17a127aec2d84eebb0a2f2baede574cebb1fa923aec7a94f6bb0de92daec272cd6bb0bcb25aec202ce6bb090b29aec322cc6bb0d8b21aec212cfabb08ab2eaec396cdabb1fdd26aec2b74eabb096d2aaec7e44cabb1fd922aec32c41741795d8600965763d1a695dad2e925761bd2715d84e5945761796615d8fe59057610167e5d8485979762e166e5d8ff9939761cb6765d8475959761a82665d8fee919761c4a7a5d86b683392b4bb0c01352ec7a3494bb0b6d392ec23b4a4bb1fdd312ec316c84bb0e5b3e2ec202cb8bb090b362ec7fcc98bb176b3a2ec3504a8bb0e25067259176b1da0c7ea22ec2c14f0bb17ff2c2ecfe3cd0bb5bf1242ecc6b4e0bb23c7282eda874c0bb771d202ec2114ff3b469d2fcec7ba4df3b0de927cec2324ef3b17a12bcedd674cf3b0ce723ced2e74f73b1f272dcec22fcd73b0abf205652e762ffe739dbece94e76104e639d84cf90e761b3e40acbecec2d1cbb3b17ff36ced86749b3b5e9d05575d6761002559d8bd8996763dc2459d86f09e6761376599d8b4c9a676419a499d848c9c67617c6519d86b18394ac33b17ff20ced7a74fd3b0bef374e57a76181e40acb74ec5ffc9d3b0a7f3b4ec25fcad3b0a77334ec5a648e39469d86009ea763f625a9d8f469aa762ffe4a9d85b69ca763f52529dbc0e98a763fba) (ReplayFast.packedGroup 6 0x1eeb2e09c30ecd8270e092609c270ce827633d2a09c2244c8270df92209cc0e4f0272eb92c09c3254d0270cad06915204e11fa701390669404e1bc660138bf19004e1cc67fe38bb197f8e2de66fe384798ad8a9fc762a33bf1d0f0caac557e38bc199f8e173647e3be5185e6af7c708012df1c5ec4d7c70b8325f1d998ce7c73ffd29f1de98cc7c71f7d21f1c5d8cfbc72e632ef1c254cdbc709f326f1c2da4ebc709432af1d5f74cbc70cf922f1c2f0cf3c71ee12cf1c37841a3169e38fd89278e160a71e38f469478e3eba61e38bee9078e18b67ee3852d97b8ec77a6ee3840593b8e141676e3858695b8e121a66e3852591b8e16967ae3849596b8e14d66ae38f7592b8e1c1272e3b19e94b8e112262e386fc90b8e2e5a7ce3981c8bae2b9c708013671c5ec499c71fb13a71c2344a9c70cd13271c291c89c70b273c71c7a64b1c70cb93471dcd8c91c708fd3871c7df4a1c72e633071c2da481c708c93fb1d2d8cbec7094737b1c7d749ec717dd3bb1c316caec70a5b33b1c202c8ec70a0b3db1c292cb6c7092b35b1d8cf41c114b63a6b19e98ae6c70e3529b1c5accc6c71eb321b1c398cfac70d632eb1c5dccdac71ef315b15358eccc675638fbe9798aaac7178332b1da98c8ac709c33cb1c276cb2c71fdb34b1c202c92c7170b38b1c206ca2c7091b30b1c352c82c75e813f31c7ed44df95e638b469b98e17064e63865e9d98e2d7a56639db68250accc733632331c8abc7ff97a6399b19698e60c63ffcb531c300494c71fb13931c7a34a4c7175d3131c33d484c717dd3e31c316cb8c70a5b3631c256c98c763bd3a31c202ca8c70a0b3231c342c88c70b0d3c31c7fccb0c70a4b3431c226c90c70b4b3831c29aca0c71eeb3031c30ec80c7171b3fd1c3824bf47287b37d1d8bb49f470d233bd1c9ae4af470d4133d1c7cf48f4709cd3dd1cbae4b7470c2135d1c26b49747089139d1ce42ca74708d731d1c32e48747300d3ed1c5d8cbb4709f336d1c95b49b470b033ad1ccd8c116d55a386009968e3f6245a38bc19e68e2dc259a38ff09a68e182249a38b9d9c68ec54651a3bb519868e141641a38f759fa8e1bb65ea384e19ba8e2eba4ea3867a94df2ed471e8d2b51c25accd470beb2351d8d14f5470e6d042a56a8e85466aa38b7092a8e2e7672a3b15194a8e123a4ec2b151dc7c4941942a385b09928af947080b2e51c242cd94709db2651c396ce94709c32a51c5d742fb964a3b1619128efe4678a394409628e113668a3854d9228e8c1a70a384059428e121660a38b759028e17b62350bf91c7f74be470e5b3791c82b4c7794f23ae919dc8e3fba5723862d99c8e1cb6472384059ec8e12165b2386f59ac8e18364b239ca09cc8e3f6a63bca991c7d44c64708d104d850c8e148e7d238b5d902b2ba470b053691c7a349a4717833a91c2bb4aa476ec33291c37948a475cc33c91da70cb2476dc33491dc88c9247080b3891c246ca2470c5b3091c5f7482470d5d3f11c2054bc471e9d3711c22349c470a6d3b11c2114ac475e813311c392c8c470d4b3d11c282cb447170b3511c24ec94471fdb112a5c88e1002522385c19888e2f06422384ed9f08e1c765c2384e19b08e16464c23a9e19d08e12c2542386309908e2ec2442385239e08e2d76582386409a08e14c6482385b19c08e19c6502387319808e2ec6402385719ff0e2ee65fc384f99bf0e10e64fc392b69df0e128657c3af2899f0e160a47c3869c9ef0e15ae5bc387029af0e13464bc385be9cf0e197a0a02a9e1c2eecc7870b47247e50f0e3d1a7dc385a69770e199a1e9cb6e1c2e6c9b87179b3ae1c202cab87090b32e1c292c8b870b1b3ce1c396cb3875e813f615a70ea38649c384059c70e83867cc2a8e1c226cc387288120e1c2d84c5857ec3844697b0e102a17dcb761c2d84ad854ec386009db0e18823d90ab61c5eeccd871e8d2361dd30cf587091d2d61c7c74d58762c32561c2734e587089b2961c202cf98562c3845d90b0e3f0e5b42be61d9c0c16095cc38bae9b30e19ea4cc3a34185f72e98717832a61d1d0cc98770c32261c5f74f1870c5b2c61d1a0cd187080b2461c33d46a6970c38bc19430e1aba60c38bae9030e13867f4384ed97d0e1bb66f43840593d0e1416774385cd95d0e17d66743959187a728e8717833da1c350c96855b4385349ad0e8886407ca5a1db50ce6870d5d29a1c5f74c6870c5b21a1d1a0cfa87080b2ea1c2bd4b8856d43ab219350e9286754384059550e7552654386f59150e1636794395919650e121669438bcd87a7292871fb138a1c2c14a287564330a1c202c82870a4b3f21c39acbc870deb3721c38249c8709053b21cd1c462e9564385829990e3d1a464385cd9e90e18b65a438f4e9a90e199a4a4395919c90e3fd65243929c9890e1a16424384829f10e1a7630a2ae21c7ec4d8870a4b2621c39ace8870deb2a21c3824c8872b233e365110e160a784386cc9610ec3fa6843854a9210ec086704384179410e1bde58fcb021c7ec480870b053fc1c5e0cbf07658337c1c25d49f070d753bc1c2dd4af071ec333c1c281c8f070aa73dc1c265cb70717f135c1ce76497070add39c1db60ca707094531c1c82bc8707088d3ec1ca204bb072c23048d5b60ef1da4d838f8e9d60e5102558384ee973f2cb07710322c1c2b9c9905798384009660e2f626983855c9260e937a7183a39e9460e1b62618385d89060e2fa27e8385e897a0e19026e83847893a0e144276839f5a95a0e2d7a7c14b341d78f416094683862d9ea0e12b65a8384059aa0e1a164a8385259ca0e2e366c82a941c7ec4c5070af52141c2054f9070e092e41d8d342fb96c83af408223299070cf73a41c2c14a90754353241c7c74890728813c41c226cb1070a9b3441c202c9107090b3841c7a2ca1070c6b3041c5bac8107091b3f81c356cbe07083b3781c252c9e070bdb3b81dec0cae0723513381cec548e071f891dd85ec0e18025b0385829ac0e2f064b0384289cc0e13ba53038b6e98c0e13864303867a9f40ead7a5d0385ca9b40e111a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f3858799fce2eee47f3ac79822daf7e71e8d2df9c292cd7e7094b25f9c202ce7e7090b29f9c5bacc7e70a9b21f9c2734fbe70b2d2ef9c99e4dbe70b95058a537cebd0275f3acf9957ce111a65f3848d917ce101679f3844d94ef2b3e71fb134f9c2c1493e71e8d38f9c2034a3e70b9530f9c382483e717f93f79dbbccbde75cfd04e65bbce3d1a4ef385969dbce4d7256f3858a99bce147646f38685827aaf5e71e992d79d080c11ad6af38f4692bce13b672f385ed94bce3fb662f3bcfc90bce10167cf38485973ce2e166cf3848d933ce107674f3854d953ce1a9664f384e6913cebd0278f3943d89ae2b1e70cc93479d52f416d148f38f469c3ced87a50f3b518983ce6f4e40f3862d9fdce14b65f73a3419bdce10164f7385059ddce101a577385ca99dce14d647738f759edce18765b7392169adced02656bca5b9c2f6ce6e779f929b9c242cc6e70a9b12d150dce2f067d73844d975ce15366d73a306935ce101675738485955ce19066573848d915ce1076797384a5965ce17b66973af40925ce13867173867a945ce50f60d22b0b9c300482e71fb13f39dfc4cbce76c533739dd6cc9ce71e993b39c5d84ace77c733339c31048ce716e13d39c7f84b4e70c113539c5cec94e70b873939d8a8ca4e725a33139c326c84e70a0b3b515f1cef0e65c73ba3982c3ad8e7091b2639c316cfd857473b239951ce15ce25a2b239c2c1488e77dd30bc15e1ce11725873a0c99a1ce100248738bd89c1ce2d1a50738fa8981ce11a2407386689fece164e5fb3acc99bece3fc64fb384099dece142657b3873199ece1ac647b384719eece2d665bb38bd99aece19664bb38bc99cece9dba53b3aed998ece149a43b3b1069f6ce3f8a1fd4aed9c5a34db6708a526d9c21b4126975b3b2d9956ce16c249b2b2d9c5b848b67173b3cd9c2e1cb3671ebb34d9c2a74c54549b3b5e99c6ce3fba51b3a191986ce18b641b3852d9face1cb65eb384ad9bacec77a4eb384059dace141656b3848599ace1a1646b38ff99eace14965ab384159aace13564ab387359cace19d652b386f598ace113642b386cd9f2ce13b65cb3871d9b2ce13164cb385a59d2ce199654b38495992ce14d644b38f759e2ce133658b3861d9a2ce2d1648b385e59c2ce183650b38b6d982ce3f5640b38b8d9fccebd025f3390469bcceae664f3386c39dcce12ce62a2ab99c2004ce6717b12399c2c14f66717ff2d99c2ee4d66759332599deb4ce66762a32999c5a14c6671f512199c2344fa670cd12e99c29c4da670b272699c5ac4ea671fe32a99c398cca6716b32299c2eccf26717b33f29564ce100269338bd8924ce2d1a71338f70944ce1bc261338700904ce2ff67e33aa19978ce419a6e33a219938ce1bc6763385f1958ce190a6633849c918ce2e727a338731968ce1ac66a33863d928ce3f7672338bd9948ce2d2662338729908ceaca67c3384c6970ce3fd26c338fe4930cefc7a7433850c826eaa8671e8d3219dfe4c2f0544338f469e0ce419a583386f19a0ce2fc6483387319c0ce2ec650338bd9980ce182640338fe99ff4eaca65fd394619bf4e135a4fd384529df4e3f7657d384e699f4e14ca47d3843e9ef4e1a525bd386ae91d92d7a70b0525e9c5e0ce7a75ed329e9c7cdcc7a7176721e9c968cfba7089b2ee9c326cdba70a9b26e9d1834eba7080b2ae9c282ccba7090b22e9c7c0cf3a70c5b2ce9c24ecd3a70bdb24e9c5f74e3a7175d28e9c270cc3a71ff520e9c81e4fda7090504d157b4e3d1a6ed3854e93b4e123a76d38f8e95b4e2eae66d384e691b4ef14672c2bd69c2004b5a717b13569c2c1495a717ff3969c7f74a5a743233169d8a8c85a70c5b3e69c296cb9a70e5b3669c256c99a759933a69d8ef4a9a708d13269c334489a71f873c69c29c4b1a709673469c202c91a70a0b3869c242ca1a70d0b3069c7f8c81a731ad3fa9da8c4bea7386937a9cd1a49ea72bcd3ba9c2ee4aea70a4b33a9c20ac8ea709ab3da9c39acb6a70ceb35a9c226c96a70d9b39a9c276ca6a70e3b31a9c262c86a70b4b3ea9c332cbaa7092b36a9c29ac9aa71eeb3aa9c266caaa70c3b32a9c5a2c8aa70c1b3ca9c5b6cb2a71fab34a9c398c92a70b2738a9c5acca2a70bb330a9c5ecc82a762533f29d594cbca708a53729c24d49ca70a353b29c5bf42fe956538b469994e3d1a46538bc19e94e149a5a5386e69a94e139a4a53b9ca9c94e1a8652538bae9ee4ac4a71e8d2129c5e0cf8a716992e29dbe4c128d6c5385829314e15da74538fee9514e1cb6645384859114e2db67853a4c99614efb26685385dd9214ec546705385239414e12ce605385dc9014e16c27e92bfc9c5a64bf2709bb37c9c7d749f276b933bc9c26b4af270e4d33c9d14548f270d433dc9c33d4b72744792e615ae4e3d1a4b938bc19ce4e139a5393ac1298e4e13864393867a9e2e2fb271e992ec9cef8cdb27176126c9c5ecceb270e632ac9c378ccb271fe322c9d664cf32720cd31515664e10026993a99185ec293270e3938c9c2d84a32708b930c9dfa4c83270bbb31515fa4e10025e938bd89ba4e2d1a4e9385ff9da4e3ea25693846899a4e19a2469384b39ea4e164e5a938b589aa4e3fc64a9384099ca4e14265293873198a4e1ac6429384719f24e2d665c9386599b24e1ce64c93b4499d24e16fa549385d69924e3d064493840e9e24e3e7a58938fe687f52d127168d2449c2ffce12709352849cc634c12708a52049c5f3410397f13860197c4e9e466f1386fa93c4e101a77138ffa95c4eb5466713aad191c4eafc67b13b18996c4e15da6b138ff692c4e86467313852394c4e2d763e6cb189c2d849a25431385c19f44e1a065d1385819b44e3efa5d7ca689c7ec4ea270b052a89c7a34ca2717832289d738cf2274fe32c89c22ecd22716bb2489c5fece2271e992889c32e4c22748132089def8cfc2709bb2f09c7d74dc2769e32709c5f74ec276a312b09cc06ccc270c5b2309c296cf427090d2d09c202cd4270a0b2509c292ce42709db2909c2d2cc427092b2109c29acf827) (ReplayFast.packedGroup 6 0x71eba8c0947ae19ea61ebadd28270a83d708013f75c2c14bdd7168d3775c2b149dd71ec53b75c275cadd71f1f3375dabac8dd7169d3d75d20b4b5d709b9310a5abaec5464aebbc519cbaee5862880a975c29a4c5d70af73a7550baeaad67ceb867a973ae121a6ceb8b86933aee4d646aaba75c5ec4a9d74f6b3275d4dac89d717713c75c7dc4b1d70d073475c2a1c91d76f6b3875c5ed4a1d717fb3075c361c81d72bd73fb5c22e4bed71eed24095bdaec2e60afaa7b5c2004eed717b12bb5c7d44ced708d123b5c35c4f6d70b712db5c7a9cd6d7086725b5d4b74e6d76173041354dae86d6636b8607975aa86d717f73eb5c303c9cd55d6b8bda9b5aec5464d6bb2398968aead746bd0587555ae3eba656b8bee915aea87a796b862d965ae14b6696ba341925ae1016716b8505945ae161a616b8525905ae16967e6b8665979ae12566e6b861d916aa9cd708b939065d9ae4b02566b85b2999ae1136466b864d9e9ae10165a6b85059a9aed8e64a6b85f585e52e4d70c012935c2c14c4d71e8d2135c5e0cf8d708512e35c7d74d8d717dd2635c316ce8d70a5b2a35c396cc8d7095b2235c202cf0d70a0b2c35c242cd0d70d0b2435c7fcce0d70a4b2835c5d2cc0d7082b2035c37acff57089b2fd5c276cdf57092b27d5c5a2cef57176b2bd5c5c6ccf571fe923d5c270cf75749cb2dd5c2414d757317525d5d96ace75740ad29d5db6acc75709cd21d5dc5d4fb5716c12ed5cbf6419c16dab8600936ae3d1a75ab8b94956ae2d5a54ecb2d5cd0e43d1945ab8fd89e6ae160a59ab8f469a6ae2f0649aba3419c6ae101a51ab8ffa986ae1c1241ab84e19faaec67a5eab86fc9baae11224eab86919daae155a56ab981c9cbb2cd57562b0bd851aae3f627aab857a96aae121a6aaba94192aae1c1272ab903c94aae4a7262ab8bca90aaead027cab85b29d30ab95717833655c5b7499570add3a55d22aca9574b733255c270c8957175d3c55c33d4b157444b3455d0dcc4b4548ab8fd89c2ae3d1a50ab8bc1982aea59640ab84e19fcae13b65f2b86ed9bcae17b64f2b8bed9dcae3fb6572bbcfc99cae1016472b85059ecae12165b2b86859acae2e164b2b85769ccae13ba532b871598cae2dd6432b848d9f4ae3e965d2b85f59b4ae1c164d2b854d9d4ae1456552b86a5994ae4b02452b84e69e4ae5102592b8ff49a4aebd02492b85969c4ae2e5a512ba565984ae9396412b9c859f8aeb6165e2b857a9b8ae1c124e2b8b449d8ae181e6a2aab15c344ccc573d132315c5ec4f4570d132d15c254c41f96a2baa15928ae16ce722b84eb948ae186e622b859b908ae2dae7c2b8523970ae2d766c2b8f9b930ae4082742bbcc192ef2a857782b3215c2bdc8857090f29e55e0ae1002582b8bd89a0ae2d1a482b85249c0ae1c92502b84a4980ae3e76402b8bc39ff2e17ce5fcb854b9bf2e3ece4fcb84b49df2e132657cb86c999f2e1cc647cb86b19ef2e12265bcb87299af2e11e24bcb86889cf2e11f20a18a9e5c2eecc79708f721e5c2004fb9717b12ee5de72cdb971f5126e5c2344eb970b712ae5c259ccb970cb922e5d6034136179cb8bfb9672e3dee69cba47e82c3a93970c0138e5c7ec4a3970b0530e5d8cf483971f193f65c5c64bd971f113765c38249d970b853b65c3504ad97080d3365c36448d97088d3d65c5e24b5970c153565c26843f294acba8a59cb2e16c22040a965c7a34c5970dc32165c5d74f9970cf52e65dabccd997444b2665c2bb4e9977bf32a65d7a04c9974f0b2265d67ccf197088d2c65c246cd1970d1b2465c202ce1970a0b2865c20acc197089b2065c24acfe971eeb2fa5c30ecde971fe927a5c2734ee9728812ba5c2cb4ce97172d23a5c9ae4f697518d2da5c3254d697668325a5c2de4e6970a1129a5ce42cc697748b21a5d852cfa974add2ea5dcb74da976d2126a5c903cea97514b2aa5c2d9cca970c3722a5c291cf2971f372ca5c335cd297204124a5d44f4e2971f3924de5452e2ec228beb0a5c20048297168d3f25da92cbc977f8b3725c29249c970e493b25c2524ac970b673325c7d9c8c970a193d25c25a4b4973a3d07295a92e2d1a4a4b85c19c92e1b3a524b85ce9892e1cee424b871b9f12e19fe5c4b8fc79b12e1a324c4b86649d12e1972544b87299912e747a0b68a225c7a34f0976c3d2c25d23ccd0970c5b2425d1a0ce097080b2825c2e54c097089b2025d093413997f8b8bd897e2e3d1a6f8b857693e2ef7e6778baf4095e2e9e16678bacf991e2e111a7b8b848d96e2e1a366b8b840592e2e1416738b841594e2e1136638b849590e2e18767d8b8ff49762e139a6d8b94409362e2e5a758b935c9562ea31a658bb3419162e16f2798b9c859662ee916698bbb459262e9916718b86b89462e16e2618b84139062e12ce7e8b852397a2e128e6e8b8fa393a2e197258f2bb45c2004ad17168d3345c2b148d1716c53d45c275cb51709b73545c7c7c9517096f3945c323ca5170a653145c332485170cb93e45c30ccb9170b693645c2b8c3f254c8b85dd92c2ae917168d2a45c2e0cc9170a3d2245c38f4f1170d3d2c45c27fcd1170b372445c313ce11709772845c32e4c1170cc92045c2164fe1709032f85c7d4cde170d630fb953c2e4b02770b8fb295c2e1136670b840591c2e2dd67b0b848d96c2e162a6b0b85ca8223296171e8d3985d67cca6177af33185c22348617091b3e85c346cba17080b3685c282c9a17082b3a85c226caa17092b3285c7bac8a170c3b3c85c7fa4b21709cd3485ca20492170dcd3885c2cb4a217172d3085c9ae48217518d3f05c3254bc1766833705c2de49c170a113b05d502cac177a0b3305c30dc8c175ff310205e82ed4165a0baff987bdad4170bff2505c7ffce41708772905c21fcc4170b8f2105c3324f8170cb92e05cd40cd81717632605c254ce8170d731d915502e2f62640b85c19102e18f2780b8b6b9602e2d6e680b845c9202e14de700b8f879402e1992600b9a819002e14327ff38bb18254abfe74df337f9d5fcc9fe70b393bf9c32e41c9d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62fb853190bee12267cfba61e83202b9f7168d367dc7f8c99f70e133a7dcb38ca9f70e63327dc2b8c89f70ba33c7dc5eccb1f716f3347dc2bcc91f7431305265c3ee11fa50fb93b1983ee1c2640fb96719fdee15c65f7b85d19bdee15e60d02a7bdc2004eef7168d2bbdc7bdccef708d723bdc2bdcf6f708b92dbdc2fdcd6f7276325bdc7f8ce6f70a1329bdc398cc6f708e321bdc298cfaf717b32ebdc5e4cdaf73be326bdd3b74eaf7381305b4555ee3fda1ef6b2bdd72ac8af7573b3cbdd31ecb2f74add34bddcb7492f76d2138bddb1eca2f76e7b30bdd2b6c82f7514b3f3dc30dc98355e7b85b08a2fadcf71783273dd71ececf771f12b3dc9604ccf7089b233dc2a6cf4f7080b2d3dc242cd4f70c5b253dc252ce4f70bdb293dc5f74c4f75e81213dc5d74f8f72b913b35571ee1ac20a46b63dc358416cd4c7bbc3d9d1ee88f6547ba76d991ee16c20e16a23dc2d841b3d787b8400961ee2f62687b8582921ee2f4a707b8bda941ee2d3a607b8fee901ee635a7fbb95e697eee18b66fbb840593eee113677bbb31d95eee1c7267bb84dc91eee3d727bbbb25d96eeec3766bbb844092eee3ea273bb846894eee19a263bb86b890eee16e27dbb8f53976ee10ce6dbb8680936ee164e75bb84b3956ee198e65bb857e916ee3d6279bb8ff1966ee8e7a69bb8731926ee1ba671bb8b59946eea6360934b0ddc20048377168d3f5ddeaecbd77084d375dc341c9d770e3f3b5dc7e3cad7716cf335dc29848d771fa12a485eaee2f625abbb8f89aaee2ee24abb8fb89caee150e52bb86c398aee2ff642bb863d9f2ee3f765cbb857e9b2ee2e624cbb84de9d2ee3fa254bba72487ac2c9770801225dc5a34f1770a492c5dc3924d1770d49245dc225ce1770b57285dc5b9cc17709e7205dc26f4fe771fd12f9dc2bf4de771731279dc2964ee77336d06ec55cee1002673b858291cee2d1a7b3bb6ed96cee14926b3b872492cee1a92733b8f9d94cee2f0e633b85f390cee152e7d3bb1ed974ee70d26d3b9a34934eef476753b8bda954ee2d3a653b844b914ee16ae793b8fee964ee635a693b95e6924ee1572713b862d944ee1016613b844d904eecc767e3b84dc978ee3d726e3b8b73938ee13ce763b945b958ee2e0a69f4b31dc7a348c7752ed37c05e8ee95d65a3b8fee9a8eed4624a3b98d69c8ee579a523b862d988ee14b6423b872d9f0ee12b65c3b84059b0ee14164c3b84859d0ee1a16543b8525990ee1356443b844d9e0ee1b36583b84ed9a0ee1316483b85a59c0ee3dd6503b861d980ee1836403b8fd59ff6e3f6a5fdb86009bf6e160a4fdb85dc9df6ee8b657dbae6199f6e73b247dba6769ef6ed9ba5bdb86a09af6e16f24bdbad0e9cf6eaa4253db8bb48b9d2c7b717b121edc2d9cfbb71e99146b5776e51ae17b0b6edd436c9bb716993aedc7a64abb761db32edc30dc8bb716d73cedc38dcb3b70a4734edc5aec93b71f5738edd75aca3b742eb260d5876e746241db86079fb6e9db65edb8bda9bb6e2d3a5cdaa76dc2004edb717b12b6dd2b6ccdb76aeb236dc5c04f5b717712d6dc7dc4d5b70a8737b552b6e100272db8bd894b6e110262db86b890b6e16e27cdb84339cdaab9b70801366dc5ec499b70bbb3a6ddb1d4a9b70881326dc7d4489b708d13c6dc3344b1b70d71346dc2dc491b70867386dc3404813550db85829836e2d1a40db8f469fd6e17065f5b8bc19bd6ea5d64f5bbe4d9dd6e109a575b86ce99d6e173a475b85219ed6e1c865b5b86839ad6e3d4e4b5b871b9cd6e70d2535b9a3498d6ebf36435ba5759f56e3fba5d5bb5189b56e635a4d5b95e69d56e18b6555b852d9956e12b6455b84059e56e1416595b86859a56e1496495b84d59c56e1cd6515b844d9856e1b36415b84ed9f96e1c765e5b84c59b96e16964e5b8f759d96e1336565b861d9996e3f56465badb29e96e17725a5bba2d9a96eb9864a5ba3419c96ed9ba525b84e19896e16f2425b85c29f16e645e5c5bb77c9b16e139a4c5b903896092e8b71fb12a2dc2c14c8b71e8d222dc5e0cf0b7080d2c2dc7fd4d0b70e09242dc270ce0b717f9282dc5d74c0b708c5202dd0bb4ff3745dd04e657e6e10026f9b860093e6e2f62779b8fd895e6e17fe679b8bff91e6e3ffe7b9b8bd296e6e2f6a6b9b8b4e92e6e1c7e739b867f94e6e3fba639bb51890e6e635a7d9b95e69766e15726d9b862d9366e77b2759b93b19566e1016659b8ff19166e1826799b85259666e1cc6699b8bb19266e14c6719b84899466e2fc6619b8b999066e12aa7e9b85a897a6e74626e9b847893a6ecd56769b848495a6e1c22669b873b91a6e1c127a9b864096a6e101a6a9b861092a6eb986729b86a094a6e6712629bba7890a6e14523bd4be4dc2004b93717b1364dd0c6c99376a1b3a4dc2204a9371f51324dc234489370cd13c4dc35c4b1370b71344dc219c91370d01384dc29c4a137736b304dc5ed4813709673f8dc2e0cbe3717ff378dc5e949e370b273b8dc2ae4ae370bb1338dc7f8c8e37473d3d8dc398cb6370dd3358dc5acc96370bb3398dcaa04a637168d318dc5eb41949431b84009f46e2f625d1b85829b46e2e024d1b8bb89d46e3ee2551b85439946e2d76451bb7b59e46e2d3a591b95e69a46e77b2491b8bda9c46e635a511b8bfd9846e1b0e411b855c9f86e419a5e1b8bf19b86e2ec64e1b86099d86e61e6561b85d89986e18f6461b8fe89e86e3d725a1b966687eead4375d6b250dd886ce4370c37290dc5b5c8435621ba00d9abaa8437441b3e0dd306cb837401b360dc2ae43e6d4c1bb1519d06ed5d6541bb5e99906e13ae701aa20dd07acf037601b2c0dd8a8cd0376aeb240ddaf4ce0370b37280ddfc4c17ad601b846b9006e160a7feb8f4697fae2f066feb9c3493fae2d3a77eba41695fae3fba67ebb51891faefa7a7beb98d696fae579a6beb8bc292fae3d7273eb862d94fae14b663ebb8c690fae77b27deb8405977ae14166debbcfc937ae19d675eb844d957ae3eb665eb8f75917ae139a79eb8ffe967ae1aba69eb8512927ae19ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ccd23b3c2aa4f6cf1ecf2db3c2bf4c0cd6b678b9b92d9e126e736786eb94d9e3d765966b1b3c200486cf0aed3eb3c5a74bacf0c3736b3c2cdc9acf16bb3ab3c7cdcaacf0a6132b3c7e848acf0ab93cb3d26f419015967846b9a59e160a496786cc9c59efcce5167845d9859e102e416784cb99dc2fccf6e672f33c7fdce8cd6e678fd89399e160a76678bc19599e14f26667873c9199e12f27a6784bd9699e195e6a6784379299e2de2726785f89499e1686626787379099e15727c67b0489719e111e6c6784dc9319efeba6c6cba33c2c14a8cf40713233da8c488cf31ad3c33caf34b0cf0d873433c2ae490cf598d3833c26e4a0cf1eb93d5d5819e2e62320ca033c2c14ff4f1e8d2fd3c5e0cdf4f0bff27d3c7ffcef4f7d472bd3d069ccf4f0d4523d3c5d14f74f0c632dd3c7e8cd74f17a325d3c5bfce74f0c8729d3c7e9cc74f0a5721d3c5ebcfb4f091f2ed3c36fcdb4f177f26d3c5d7ceb4f0d372ad3c270ccb4f09db22d3c2f6cf34f080b2cd3c242cd34f09cb24d3c2dace34f0e0b28d3c2a6cc34f6c8713355069e3d1a7ea785ff97a9e3ffe6ea7b86393a9ee94e76a78b7f95a9e190e66a7852b91a9e2f5e7aa7848f96a9e1b7e6aa78bbf92a9e2ebe72a7869b94a9e8c1a62a79b1e90a9e12167ca787059729e2ed66ca7b6439329eda0e1e8cba53d129ca94f2a513253c33dcd64d44a78fd89e29e160a58a78f469a29e2f0648a784ba9c29e132e50a786f79829e137e40a78fdf9fc9e146e5f2785469bc9e1b324f278b4e9dc9e163657279c3499c9e415e472784859ec9e1ada5b278bb582b92d64f1e8d2593dab1ce64f6d272993c287cc64f171f2193c2334fa4f62312e93d183440816d278fd89349e160a75278f469549e2f066527b4139149ea38e79278f669649e187a69278b439249e177e71278fa69449e2e8661278b9b9049e1b327e278b4e9789e48da6e279bd69389e101676278ff99589e14966627b6139189e4cd67a27aec69689e54166a278bb59289e191a722785469489e12166227857a9089e2f567c2787049709e171208c4b613c2c14984f0e393a13c2ee4a84f09b93213c37fc884f0a4f3c13c26f4b04f0db520485a09e160a48278f469c09e2f06502785669809e2f3a4027842e9ff1e129a5fc7849b9bf1e1b324fc78b4e9df1eb60e57c7923699f1e6f5a47c7852d9ef1e1cb65bc784ad9af1e885a4bc784059cf1e141653c7848598f1e1a1643c786229f71e13725dc78ff99b71e19964dc784959d71e2ed655c78b8d9971e6fe645c78b729e71e151a59c784f49a71e1c4a49c7848a9c71e11320ca8a8e3c2c14c38f1e8d20e3d8b1cfd8f460d2f63cd8f4dd8f0e452763c242ced8f0e0b2b63c5daccd8f68c72363c22ecf58f0ccd2d63c8104cee16ac7858292b1e2dc272c78f5d94b1e1b326886b163c3004858f1e8d3e63d1834b98f363d3663c242c998f0e0b3a63c2f2ca98f176b3263da31c898f0b493c63c3334b18f204115465a31e3d1a48c792c09b41ae18f0c012863c7ec4c18f0b052063c2ffcfe8f1fff2fa3c3904de8f094127a3c7fc4ee8f08092ba3c2cecce8f0e2723a3c329cf68f0ba72da3c7e9cd68f0a6725a3c399ce68f0e4729a3c3664c68f169d21a3c91b4a6e17d478fd89751e160a6d4785ff9351e3ffe75478fa29551e108a654784a29151e168a79478fc49651e9c8e69478ff89251e10127147859d9451e1c4e614785d39051e3f4e7e4787339791e1c8e6e478b4e99dc29c8f1e8d3b23c2ffcac8f1fff3323d211c8c8f095f3d23c2d7cb48f175f3523c237c948f09fb3923c2c5ca48f092f3123c5dbc848f17d73e23ce08cb88f31a33623c252c988f33d93a23d3424a88f4cb13223c242c888f7b713c23c5b94b08f0be93423c2a6cd159484785ff9c11eef0e504784179811e1bde4047850f9fe1e123e5f878b8f9be1e1bae4f878b4e988c2ef0f0bff2bc3de61ccf0f5b8723c3c221cf70f0dbf234356e1e3f626b87a9c392e1e2dc2738785049a21aa70f1fb131c3c5e0c870f65873ec3c25d4bb0f0d7536c3c265c9b0f0a373ac3c7c34ab0f169d2ec65961ee90e4587845d9821af30f1fb12cc3c7a34d30f178324c3c2ffce30f097928c3c2decc30f081720c3c36bcfd0f17af2f43c31bcdd0f1ed72743c5a74ed0f442d2b43df0b4cd0f7f5d1d1751a1e3d1a7a8785ff96a1ee90e6a878b7f92a1e190e7287852b94a1e2efe6287869b90a1ebd027c87a3069721ed71a6c87844e9321e1a3a09ccba43da21ca90f60873243c215c890f0d573c43c5d9cb10f169d2c845a21e3e0e488784c39c21e3d7650878b4e901c2c10f5e812043c292cfe0f094b2f83c202cde0f090b2783c316cee0f0a9b2b83d6c1cce0f53072383c5cdcf60f169d35c656c1e3d1a6b078bc192c1e2f3a73078fce85f72a60f2581351858c1e160a430785ff9f41e10c65d07863187bfada0f16e52683c93acbd1975078bb59541e168a2e3cb283c2ffc8a0f1fff3c83c3354b20f17550baf5a41e2d1a4907a1898e202e20f08012883c2c14c20f168d2083d95ecfc0f0a992f03c3664dc0f09992703d9fecec0f17b52b03d881ccc0f0a492303c3924f40f1f3b2d03c5e1cd40f0be72503c2a5ce40f0b672903db1ecbbb5620784009081e2f627c07b4039701e11026c078fa89301e11a2740786b89501e16e264078f539101e10ce780785239601eb8f652dcb403c2bdce00d48078fed8270ae00f380f2803c235cc00f17f72003c2eecfff708f72ffdc303cdff7090f27fdc2fdceff70b0f2bfdc22e4f01967fbaf3d91fee181e7bfb840096fee2d1a6bfbb6fd92fee149273fb872494fee3e7663fb8bc390fee17ce7dfb854b977eebbb60b66b6fdc23dc9bf7090f3afdc2d1cabf717f732fdc2eec8bf74f7b045b5e7ee7ada59fb8bd99a7ee3f6649fb87319c7ee2ec651fb8ff1987ee1a2641fb86d89fbeeee7a0bb0af7dc2004ddf717b1277dc5d04edf70dd12b7dc2994cdf708f1237dc30d4f5f70b132d7dc340cd5f70ae3257dc37cc4ad972fb840094bee2f62) (ReplayFast.packedGroup 6 0x66778669919de15e67a77a06e969de13726a778f5c929de83ea7277afdb8353aa4ef0d0f313bd1edc84ef0a0f38835f1de160a5c778b469b1de127e4c77bc069d1de4ec65477849b991de3fc6447787099e1de137258778f5c9a1de1cc6487785719c1de83ea50778f67981de1aa6407786699fede15e65fb7847e9bede3f5a6066a7dbc2ffcef6f17ff2bdbc3554cf6f0b55073f51ede160a7bb78bc196ede17fe6bb7850792edefd6e73b79c6994ede18c663b78bd190ede3f467db7869f976de13866db785ed936de121675b7854d956ded96e65b785ff916de15da79b7a01b966de836e69b7ad5b926de1a6e71b793b1946deb9f661b7847e88d9a836f0bff3d5b5fade71a65eb785ff9bade8c1a4eb7a45b9daded56e0d3eab5bd34dccd6f090b235bc252cb0617ab7a61b85e7ab56f6c870f465aade17fe4ab7bc5b9cade856e52b7af4098adeb96e094aa15bc2ffcf96f363d2e5bc242cd96f54b7265bc5e7ce96f79fb2c5b552de17fe64b7a69b912def01a0d36bc5bc2bb46dc558b785ff9a2dee46e179ea45bd01f4e16f1e99285bd7cdcc16f17a5205bd94dcfe6f2f6d3ab557cdeaaf66f3785fb93cdee46e1ef6bb9bc5eccae6f1fb3339bc21cc8e6f0e633d9bc5d8cb66f0ae3359bc7f8c966f0d13399bc338ca66f0bb1319bc36c4866f08013e9bc5ec4ba6f0bd1369bc5f44a7594d3787059d4de2ed655379dec9329aca6f17b1229bc2ffcf26f17ff2c9bc7ffcd26f17b3249bc7ecce26f0e63289bc5d8cc26f0de3209bc7f8cfc6f0b332f1bc344cdc6f0955271bc3544ec6f0b512b1bc2ec4cc6f0db1231bc3424e8797a378bd0968debcae38d2b51bc5bac946f396d3ede5c8de806e5237a89e930dac46f1fff211bc26fcf86f095f2e1bc2354d86f5bd72c76530de10027437b87d950deb9f66437aeeb910de1b62783785d8960de1cc668378698920de1662703785e9940de2ee66037af7d83202806f0a633febc2d8cbfaf0ce337ebc398c9faf17633bebc2b8cafaf177333ebc27cc8faf08733debc95b4932d5bd78fd89af5e2f064bd7ada19cf5e888653d784ba98f5e1aea43d784cb9f75efb061f0caeebc36c4dbaf0bb126ebc34c4ebaf0b31397d5575e152a7106b2ebd2b5c8baf6d393cebd1834b3af25a30f9b5a75e3f6249d7856d9c75e2db651d784059875e121641d785259fb5e16365ed786469bb5e151a4ed784068fe72edaf1e8d2b6bc360ccdaf7e8d236bcbabcf5af277d2d6bceeec41056ad7a86b8367a95af0e47396bc5cdca5af0dd7316bc7b5c85af1ebb3e6bc30dc80f95cd796578badad9af1783266bc9bf4e9af091b2a6bc346cc9af080b226bc282cf1af0deb2c6bc276cd1af1eeb246bdbe5ce1af2eaf11285435e166a60d79edd9035ee20e0ddebfabc2c14beaf0bff37abc7ffc9eaf17a13babd795caeaf099d33abc5c1c8eaf0da73dabc7e5cb6af09af35abc307c96af1ebf39abc2dfca6af1f7f31abc357c86af0c633eabc2354baaf0b0536abd11ec9aaf0d613aabc38dcaaaf0d9932abc5a748aaf31ad3cabcaf34b2af6a3134abdbf4492af598d38abc2cd4a2af17b530abc38e482af09b93f2bc7ae4c3755e5785829b95e1ac24e57a8cb9d95ee32e5657aa2b9995e46d24657ba2b9e95e5de65a57b62b9a95ebcf64a57a12b9c95e18c65257b3cb9895eab2e7c56a12bc2ffc75717c5785829715e1b324c56b62bc7ffc52854c57846a99dc2e8af0b61057d5515e15da6457af3d9115e17fe78579d5c9615e160a68578fff9215e18c67057848e9415e3e3a6057854e9015ebf2e7f97846a8a50abf2f371f3bcb5be5e2eba4f97867a82c52ef2f67972bcbcbbcc8f2d679785b082e7a8f2f5b973dcbc2d842df55b978fff9ae5e52864b97b6609ce5e3d1a539784e698e5e46d24397aacb9f65e8c1a5d97859a9b65e16c24d97857d9965aeb2f710706fd5565e16c20a2eb2cbc20048b2f0b613ccbc7e7cb32f169f34cbd559c18bd4997b4838340ae32f0b6106135465e3f62619785829065e17fe7e978fff97a5e2f4a6e97b28393a5e80ce7697859a95a5e2f6a6697b64b91a5e3fe27a97840496a5e16766a97871392a5e174e72978fd394a5e1cce6297a3b890a5e18c67c97b1b39725e1b326770b64bc2004992f1fb13a4bc2c14a92f1e8d324bc5e0c892f0bff3c4bc7ffcb12f53e7344bc397c912f095f384bc2d7ca12f175f304bc7d7c812f08df3f8bc7becbe2f09fb378bc2c5c9e2f092f3b8bc5dbcae2f17d7338bc337c8e2f0a5f3d8bc318cb62f6367358bc3664962f0a61398bc7e84a62f0ab9318bc3204862f60913e8bc298cba2f0963368bc2d8c9a2f1f633a8bc338caa2f49bd328bc7a3c8a2f0e633c8bc358cb22f1763348bc238c922f0ae3388bc26e4a22f1773308bc2b4c822f09f33f0bc2d4cbc2f0873370bc95b49c2f0b993b0bd079cac2f1f4f330bd3f9c8c2f2ccd3d0bc272cb42f0dcb350bc2f2c942f080b390bc282ca42f090b310bc292c842f0e1b3e0bc226cb82f09db360bc286c982f17ab3a0bc2c6ca82f0e5b320bce08c882f1fdd3c0bc20f4b02f37a3340bc350c902f0e23380bc2574a02f0a23300bc2314802f09cd3ff3c2234bfcf0b8937f3c2b741c194fe78f469df9e3fe657e7858599f9e101647e78b859ef9e13965be78b4d9af9e1bd24be785f49cf9e2f522e4ca9f3c2c14c7cf36b921f3c318cfbcf63672ef3dad9cdbcf0d9926f3da79cebcf51e72af3c7deccbcf082f22f3c37bcf3cf0a1f2cf3c5c7ccee169e78fd89279e181271e785049ab1aa3cf56e730f3c343cb2cd41e78b469fb9e15fa5ee78b989bb9eaaea4ee786ec9db9e3f5a0a4cab73c2004cdcf0b052373c7a34f5cf0acd2d73c2c1cd5cf16bf2573c23fce5cf5b072973c2bfcc5cf093f2173c316cf9cf0e5b2e73c2984d9cf1fa12673c2ae4e9cf080b2a73c242cc9cf0c812273d8244f1cf1ff32c73c2f2cd1cf0a632473c258ce1cf1f632873c213cc1cf0e632073c358cfecf08e32fb3c26e4decf177327b3c2b4ceecf0b532bb3c37a4cecf))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b5927d7dd41cda7177af85dd95ebe181e67af867b91ebe3fee7baf8ba396ebea75e6baf864e92ebe4b4673af8b7d91832a75f0b0531d7c7a34875f17833ed7df13cbb5f6d3936d7c2d149b5f0e453ad7ca8f4ab5f17bb32d7d18348b5f363d3cd7c242cb35f176b34d7c5b6c935f0d8338d7c260ca35f7e8d30d7c9df4835f087d3f57c2734bd5f09fd3757c270c9d5f09db3b57c202cad5f091b3357c2a348d5f3f030f7b5eabe2f4a5aaf85dd9aabe136a4aaf847b9cabe181e52afbc1798abe2f7642afba979f2be19ee5cafa7979b2be2e8e4caf85829d2bef89e54afb1de992be8c1a44af92d19e2be941a58af85a29a2be3f0a48af87229c2be6c7a50af937e982bed3ae40af84859fcbe12365f2f84059bcbe13b676d6a797c3004ee5f0b052b97c7a34ce5f17832397c2714f65f0dc52d97c2f14d65f1fc72597db35ce65f6a372997c2d14c65f5e812197dbe5cfa5f0d4b2e97cf144da5f170b2697c5b74900d752fbc97954bea45e652f858f914beb0ca08eebc97c2004b25f17b13497c7ffc925f086f3897c2cbca25f3a1f3097c22e4825f24933f17caf8cbc5f0e553717c830c9c5f3be33b17dbe64ac5f0bb13317c25948c5f17633d17c5d04b45f09e33517c5f8c945f0b513917c34241621522fa727988be985e422f85769f0be4b465c2fa3069b0beb9ae0d26a617c2c14e85f4a0d2a17c2664c85f0df72217ce87c116d782f8fd8960be3d1a682f8bc1920be12ea702f86ba940be16ea602f8503900be1bde7fcf8bdf97f3e3de26fcf8bf893f3e8b1e77cf848d95f3e1a3667cf8b8d91f3e10167bcf850596f3e1a166bcf86c592f3e1bd673cf844d94f3e131663cf8f7590f3e12b67dcf92d19773e5dba6dcf863b9373ecb9e75cf84e69573ed75a78dcb2e7c21448b9f0d5d3ce7c2c54b39f089534e7c2494192149cf859a9c73e3fee51cf84009873e2f6241cfbe279fb3e999e5ecf84409bb3e2ea24ecf8fa89db3e2e7656cf8b6399b3e178e46cf8f539eb3e10ce5acf84b39ab3e148e4acfaac79cb3e2f6a52cf841398b3e164e42cf845c9f33e1caa5ccf8b929b33e44ee0bb0a667c5a34e99f0b832a67df13cc99f5f4f2267c2134f19f0e432c67c341cd19f17072467c369ce19f09af2867c307cc19f0cff2067c38dcfe9f17b5356b57d3e2f766f4f8b7b93d3e11ae774f8ba395d3e1002674fbe2791d3eb29e7b4f8b8096d3e12f66b4f854392d3e1b0e734f906694d3eeb2e634f8bda90d3e1bc67d4f8bf19753e15f66d4f8bfd9353e1cc6754f8bb19553e1caa654f8b929153e2f66794f8fe98cc6ab29f414f34a7d453c929f17b538a7df13c161d514fbe279853ea49e0c5ea0a7c23dcfc9f0af72f27dc93cdc9f564f2727c2f7cec9f08b9271e5593e1172664fb1279193e77c67a4f8bd99693e57c66a4f87319293e43c60adeb927c33dcbf1d524f8bda87bdac49f35b72127cb2bc1bed7c4f86019713e2fee6c4f86739413a989f0b053a27c2d14a89f0d993227cd8f4889f0b673c27c242cb09f17613427c382c909f176b3827da31c1c2d504f86079813e121e404f847b93e3aff1f5a2d205657e3e166a55d6b7c7df15cda414f8f857b9ee3aef1f0b612bc7c3584cf1f096f23c7d5a3c13ad7b8f85a39963ab71f460d35c7d8ef4971f288139c7da8c4a71f083d31c7cbb74871f25333ec7ce2bcbb1f0c5d36c7c35749b1f09ad3ac7d077488b9558fb8838249acb1f0ab924c75163e3f62798f8bc19663e12ea698f86ba87c32931f0db538c7c2eeca31f7a3730c7da83c831f38d33f47c2c14bd1f0bff3747dda3c9d1f0c6307075da3ef51e36b8ab47d941ccd1f460d2347d6adcad6d7a8f952896a3e11aa6a8fb6be92a3e15da728f868794a3e160a628fbd0790a3e14d27c8f86cc9723ea91e6c8f8f839323e174e748fbe3b963b2a91f0b053247da43c891f17a53c47dac3cb11f508f3447c2dec911f09c73847db5dc81b9508f85829823e8792408fb7879fc3e19f65f0f8fe395bdade1f17bb2787c5d1cee1f0b052b87d63b4ce1f4d7d2387c26e4f61f1eb92d87d9ddc192d6b0f8fd892c3e160a730f8bc194c3e12ea630f86ba90c3e140e7d0f85539743ec8ba6d0faa7e9343e1372750f8f5c9543e18ba650f8fae9143e2f1e790f863b9643e2d325c4cb487c2c14921f0cf73887d2834a21f0a073087c2a9c821f0def3f07c7b7cbc1f1e9f3707d88dc9c1f3d6d3b07d87f4ac1f09453307caf8c8c1f16991dae5e83e11ae5a0fbb9b8bdb2d41f0c012507c7ec4e41f0b052907c2ffcc41f17ff2107c7ffcf81f0a952e07df7dcd81f0c412607c2904e81f1fe12a07c3044c81f0c092207c2824f01f09fb2c07c241cd01f1f072407c321ce01f09872807c37c4c01f4fb72007c318cffef57f72ffbc7aecdfef1e9927fbd16f4efef1fed2ebb55fde160a67f786cc91fdec9927bf7b9fb96fde15da6bf78b4e92fde91fa16fab9fbc5e0ca7ef52d931fbc270c87ef226b3cfc5f7de54a25df7a7db9b7de2e8e4df785829d7de17fe55f78bff997ded9ee45f784179e7de1bde59f78bf79a7de143e49f7848f9c7de2e3e51f78631987de95ee41f7b77b9fbde1bae5ef7bc0682bbaddef0b05277bc3664edef169d2b7bde3b4cdef09b9237bc7ae4f5ef0aef2d7bc2a3cd5ef45770ba752bde160a72f786b794bdeb9ee62f786cc90bde88867cf7b47e9b4e2b9ef291d247e5b3de160a4cf785ff9d3de2ffe54f7b5bb993de102e44f784cb9e3de172e58f7842b9a3de14ae48f786ab9c3de18c650f7864b983de160a40f7adbb9fdde1b325f77bdbb9bdde2d3a4f77bc769ddde137257778f5c99dde3dce4777a2bb8379af6ef62c3048b56ddef01a1766b5bbce34c96ef36b939bbc2c14a6ef0c6331bbc7fdc86ef52773ebbc31bcf2ed5d77b29b8bdb2daef09b926bbc7ae4eaef088f2abbc353ccaef1f2f22bbde72461e579778582965de2d1a69778f97925de4ec67177bc06945de3fc661778709905de8e7a7e778f6b979de1cc66e778571939de15da767786cc959de1aa6) (ReplayFast.packedGroup 6 0x99d3cdfc269cb37f179734dfc7abc937f081f2f2b5c6fe19ce413ea8dfc2ffcc37f4ebf20dfc5e9cfd7f0c572f5fc2ebcdd7f0e1f3fab53afe11aa76bfa99f95afec17e66bfa45f91afe997e7abfa95f96afef97e6abf8bdc92afe2d8e72bf8fe79fd5aa57f1751315fc7b1c857f17c73fab5f2fe8c1a5cbfb1de9b2fefc7e64bea65fc3314e97f0bc72a5fc5f3cfead64bfbe27912feef1e78bfaf9f962fe12ce68bf85379fd5a917f173b385fc35eca17f08fb3fab582fe3f0e40bf8ff39fcfe142e7f56af9fc2c14de7f25a3279fd29bcee7f363d2b9fc242cce7f0e0b239fc5dacf67f175b2d9fda31cd67f726f259fcf4f4e67f0d992f3d54cfef89e633f862490cfe19767d3f8423974fe2fce6d3f860b934fe16ae753fa306954fefc7e653f92d1914fe989e793fa537964fe4a66693f9c57924fe7bba713fa4e4944fe1216613f8bad9c9ba827f6e3f1b5c5f8fe15b65e3fb21885b6adc7f0b05271fd83bcec7f0a692b1fc3664cc7f236f231fc7ec4f47f1fff2d1fdf13cd47f795f251fd90fce47f6fdf291fc5b84c47f0c09211fc2824f87f173b2e1fc27ecd87f1707261fc7c1ce87f09872a1fd5d7c170d643f8fd8910fe3ffe783fbe27960fe2ea2683f8ff8920fe1012703f859d940fe1c4e603f86d3900fe174e7fdf873397f7eaebe0d66b7efc7ffc9fbf7c4f3befc283cafbf63df33efc7dec8fbf0bc73defc20bcb7bf176f35efc37bc97bf0c1f39efc5c7ca7bf575f044f58f7e54a243df867b9f77e160a5ddf8f469b77e2f064ddfbe279d77e99be55df8f669977e187a45df86619e77e2d0e59df86339a77e3f5e49df868f9c77e177e51df8fbf9877e1bfe41df85dc9fb7e153a5edf972e9bb7e15b64edf8f6d9db7e101656df868599b7e3fe646df85259eb7e2f965adf8fb59ab7e4cd64adfaf409cb7e2e7e52dfa67798b7e10be42dfb4eb9f37e2d325cdf8bef9b37e136a639ea66fc2c14e9bf7c4f2a6fda37cc9bf7f5f226fc7e1cf1bf08a72c6fd037c12cd68df85829237ef89e70df845d9437e100e60df86c39037e17725b8ebfafdf13cbebf675f37afc265c9ebf1f973bafc5d5caebf0a9d21e459d7ef89e475fa5af9ed7e153a5b5f94409ad7e18fe460ca5afc2c14e6bf7c4f29afd357cc6bf0c7f21afd163cfabf0bb92eafc2c6cdabf2b3d0b8d5357e160a755fbe279557efe92655fadc79157e17720cfebcafc2cd4b2bf2a5134afc300492bf1fb138afc7a34a2bf178330afdf13c82bf4a9f3f2fc21d4bcbf0975372fc35d49cbf0b753b2fc7b0cacbf0807332fc281c8cbf08a73d2fc2a9cb4bf0997352fc22bc94bf1eef392fc37bca4bf1ebf312fc26fc84bf17bf3e2fc7efcb8bf1ef1362fc5fc498bf0c7f3a2fc2a74a8bf17b5322fc7a7c88bf0c3f3c2fda67cb0bf6d9f342fc31dc90bf639f382fc7b7ca0bf58dd302fd36b480bf083d3fcfc3574bf3f09cd37cfc226c9f3f0c9b3bcfc202caf3f0a0b33cfc7a2c8f3f0c6b3dcfc5bacb73f0b8b35cfc25ac973f0beb39cfd0eb4a73f0a813ed658e7e2d1a439f92db9f67e595e5d9f86d69dfbadb3f1f5d26cfcbb74eb3f6ead2acfc296ccb3f1edf22cfc282cf33f3c732ccfc7bac6bbd699f8b4c9267e2d0a719f863b9467e4ec6619f8fae9067e5dba7e9fb75697a7e14266e9f852d93a7e3dbe769f847195a7e1416669f872a91a7e2e4a7a9f841996a7e3dd66a9f9aef82192953f1fb1394fdf13ca53f749f314fc3024853f17073e4fc7c1cb93f0987364fc2e1c993f17b532d95d27e141e549f867b9927ef89e449fa04f9e27e2ea2589f859d9a27e1b4e489f87339c27e1ace509f854e9827e2f6a40aca04fc2004fe3f17b12f8fc5a34de3f7c4f278fdf87cee3f08812b8fc7d44ce3f08d1238fc3344f63f1f872d8fc2f1cd63f1ea7258fc219ce63f0c67298fc259cc63f558f218fc5ed4fa3f08272e8fc2c9cda3f0e55268fc5c94ea3f16b12a8fc7f8cca3f0a13228fc398cf23f08e32c8fc5accd23f17b3248fc20cce23f0935288fdb8f4c23f0e65208fc2eb414997e1f84009787e2f626e1f8b469387ef89e761faf779587e803e661f8b809187e13c27a1f85f09687e11766a1f8fbd9287e1a0e721f85439487e2d0e621f86c39087eeb2e7c1f8bda9707e15f66c1f8bfd9307e1caa741f8b929507e419a641f86f19107e2fc6781f96639607e1cc6681f8bb19207e1266701f8fe99407e3d2a601f86d683992803f4bef3ff7dc53cbfdf0a9d37f7c5ed49fdf0d0f31515dfbe100257efab1e99fbe1caa47ef9e399efbe2e4a5befa51e9afbe104a0c80a5f7c5a34e7df0b8329f7c2ffcc7df7c4f21f7c2134fbdf0a432ef7c390cdbdf1f9726f7c307cebdf1f7f2af7c3634cbdf178d22f7c33fcf3df5f8f2cf7c5ed4d3df0ddf24f7c367ce3df0e3f28f7c3954c3df249320f7c5c94fddf78a5073257bbe2d326eef84c293bbe150a76ef8b4295bbe177666ef860791bbef89e7aefa57796bbe2eae6aef8bda933ba95df7c4f3977d73bca5df17b53177c5a7485df089f3e77c37fcff1d5cefbe279b3be161e4cef85829d3be3d1a54ef8bc1993be177244ef854e9e3be815a58ef859e9a3be2e7a48ef86bb9c3be3d0650ef91418bb72c1df1fff2077df13cfedf17f72fb7dd9bcdedf0a9927b7c7a64eedf16852bb7c291ccedf0e3723b7c7cdcf6df0b372db7c24dcd6df0a3725b7c391ce6df173729b7c5f5cc6df176721b7c5aecfadf0dd72eb7c7b5cdadf1ebb26b7c275ceadf16d72ab7c2354cadf65d722b7c2cd4f2df17b52cb7c20dcd2df5f8f24b7c2f5ce2df62a328b7c7f5cc2df0aed20b7deaf4fcdf0e552f37c5c94dcdf0a132737cdc341cc9766f8507959be15ce666f8687919be54a27a6f846a969be939e6a6f85a39d1ba94df798d05825c9be160a526f8f46989be1c8a426f86dc9f1be715e5c6f980d9b1be4a664c6f872697a62e8df0af72a37c235cc8df714f2237c2c14f0df7aaf2c37ddebcd0df1f7b2437c33ece0df1fc72837c20bcc0df0def2037c307cff5f0d6f2fd7c3274df5f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7bbf38bfdc6fca2ff7c4f30bfc5e8482ff45bf3f3fdbefcbcff43bf373fc2cd49cff6a7f3b3fd19fcacff0b57333fc5ed4c8f5467f85ff9e9febd7e5a7f846a989fad4ff7c4f253fc259ce4ff17b5293fc2d84104d627faadf909fef89e7c7fbc3f971fefeae6c7f8bdc931fe1cf6747f8b57951fe14de647fb690911fe153a6f8ebc3fc2c14b0ff7c4f343fc5dec90ff1fcf383fc7fbca0ff1f1f303fc903c80ff17b53fdfc2a74bf7f0d9931515befe3ffe4fbf86af9defe144e57bf868b99efe1c5e47bf85b79795af77f0bff2ddfc319cd77f0e5725dfc7ebce77f0d1f29dfc5bfcc77f7f57371f50efee37e7dbf8bd0976fe8b7e6dbfa8df936fe114e75bf8b4b956fe115e65bf8f779fd5a8b7f) (ReplayFast.packedGroup 0 0x115fef89e797fb4bf965fec60e38d2b4bfce34c92ff))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| pos 23 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 23 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 23 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 46, 65, 85, 152, 174, 212, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| pos 23 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h46, h65, h85, h152, h174, h212, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b42 b76 b87 b106 b107
