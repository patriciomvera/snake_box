import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 119691183188135269071143044)))) (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)))))) (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467912))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 1946378251))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454295) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 127550160291364786691915910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258023)) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 135802505322663) (leaf 132386453874649108426571926))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 61028331806791) (leaf 61029271347279)) (.fork (leaf 61028331806735) (leaf 100949364644900102929465414))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 123709085524113)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 46734814781461) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (leaf 65426781003847))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 105181121531399715726917660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (leaf 52232641437727))) (.fork (.fork (leaf 69825364353055) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15369789635))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 16309313731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8523833451)) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4325683))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (leaf 4325687))) (.fork (.fork (leaf 4358455) (leaf 4227389)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4211027))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 4227417) (leaf 4260185))) (.fork (.fork (leaf 4325721) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4227429))) (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4440453))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4473237)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (leaf 4424125))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4407763))) (.fork (.fork (leaf 4473299) (leaf 4407767)) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4489695))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424181)) (.fork (leaf 4440565) (leaf 4473333))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 123156845821996)) (.fork (leaf 11543601196) (leaf 11543666732))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (leaf 136351119769646))) (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))))) (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 14227767363)))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 1794115) (leaf 1794243))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 123159664394326) (.fork (leaf 14362239062) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a2986b18218c2ed608eb0419824cc1dd60a6b06f1829f457912029850d82c6c1c360f1b04c38249c4a812bc986fe8280a6793086312988e9c27b93327106f14b726126635c98479834624b930a3305b54e7263ffe0ce7063a8205a43930dad050e839f4651136c986048e74411113ac9841a8ab2679c20d029964c37f419b122c986fe8f8c279930cb30bb58c4c410c524c99464880247c6128c986b1827f460423f499d508378a5e9317f30b958c0841db13b498419821aa5693176b0575820cc3e6608730fd9889224a93080106048260416a217510584828dc166e2af09324c20cc10e633509524cd54471a2224999a882fc278930dad068e83874489308631ef08340a50931fa30fae85dac10660daa97c4c210c10c639e105ba4ee2612360d1b05ad4ce2616360e4091c4c20cc2ee53d898419826ca5b131773068c4d62616420cd892c4c2e94164a09fd0501821ac1cd608330599821cc1096335105724ca2610c60b190bb5820cc1de5348985a48296c1a36083a9444c3624182a37a104ed4fc261c360c5a9784c358c10e60e73041987ccc10d6176b0bf58280c10c609fd07098378a52130cb104444c4261e360b1a9084c5d2c3e660af3068c4d826172a0dd49304c3024174a0d250fd2822243f120f129604c2bf44012176b041985fcc13d20ad89004c36b41ac61fa3043182d741b860ad90bf987fcc10660a331eb8827ac64a139f186b187f4c1c660833049985dac7ae20deb13284ebc610661fd29578cd34413e132f186d68fdc414ba1fa30bb582bac10661f33043987ecc6ee13f719aa88e3446ee3335106f849dc61bc60dc306294adc615920ae499b8c2e04116208889eb8c36b410d6176b05018e5c614ba1fa294b8c36b41ac6227105018297411fa1fa31d38c378c2ed63271841983baa44e30d630435829ac106609330775823ac1bc60dc30fd14fec619920ed897d8c2e04156209d104444eec61ac61fd30719820cc1266086b0bb5837ac140629b18fd18c6c62f260de290d8c358c41620833043983bac66a20de306f882ecc3f6609330f99829ac15d60a030bc987e8a41630d6304d9821ac2ed60df1050187e8c66a2179307398378c3e6617ea9298c2e94164a09fd1f184c4c610860c4307184f8c61b5a0ed90bf987fcc10660a33043585dac3e560a031a18c218c48630a1d06764e0c61b5a0d63050e82e0c4fa20de297e8c24cc14d635d093e8c2e94164a09fd050183b6410d62dd1841985fca6ba30dfd043a8240a73a30dad06b1821cc14e60e730419824cc3e66086b0bb5822ac2fd621909e68c3b6459a30999058c4d34644a20afd1c68c358c13660bb30fd9820cc12661f330775829ac15d6365099a8c3024174a09290714822226aa30d630439839cc10661f33043585dac2fd636518501899463f46086306e18c94614260de29128c36b413663be106d687ecc55221f33050e82bac10c53f9184008318412c20b8093c8c36b41ac61fd3071985ccc106609330f99821ac2ed60deb05558864610c60ced050e82e0c140609fd06f14aa461b5a0d6304d982ecc3f660833049987ccc2e560eeb053582bac19da0a030431827f456230b8306f14cc4618120ba506d6826cc2ed60df10431824a4108608890676829cc126608aa9308c20cc1266172b0775829ac7a413c1185d682e7470213411845e890463e7a0bde9c08c7e741b252811841987f4c170120118400838cc11e63e2105c049f8612720ba49df0c33b457c308330b954cf86164a0de291f0c280c7bc330e104754b7863f860cec9af0c5e0c10c525e198f085dca73c321e10fb54a7861066176a98f0c20cc111521e1851982f2a7dc30b630ffe8f2826dc309331370c23cc12313ae18bc3826b255c30aa10ff84cb861e360cda9170c7f5479c30a6b04998352a69c30e65068c493861a320d0304798c38612660a6a9070ce1041b113f61850485e9416c60bdb0fbd82e1c124e3ba106c483ab41052172d060a8264c1025316185888233a42c31f7b060a4f98614120b63062d8256c1c36089b04ed8289c2f0e0d89040985cb41d5938618fea8246460c3174b0f9982bca7f430ea504094be8616a608129bd0c386c16f527a1878d82e1a77430b8704938f004135923a185d68291c3f8e081d12d0c298c19ba096294d0c326414b131a185d28358c4c82282106814da8614661ff3066c4ea861156093306f54ca865a4217a49150c386c130d3ca1844985df259430c1304094d2861b5a0d630fe98dc845f8130a186d68358c10e629c11b90c20cc177a17bd1a404ac86175a0c9d06ce8258a7a43264117104b4861ce209a50614494861002340106044a48616320e99068c484863e6a0db49f10c3ba412312e2186d68358c444217bd18108f9041bc5222185d2836b41ac60e03048182ef450430cd306f14c0861b5a0d630bde8c3025f830ba506d68358c3fa60e330b99820cc12661f330435837ac15562cc094e0c2e941b5a0d630439829cc1ce60833049987ccc10d608ab0bf58b3064c820de306698f904120630c1857e833b241830c090fff833bc1111374186048e5041ac53b4186fe8240a56831f5b066d8386c1e360a2705c38950678020eac9ca0c3b8c1111294186048358c16120de29f20c2e9419a60a7d068149906174a08d304fe8240a64830bb50435820cc19952c41841987f2a68830a3306354910615220b809c20c386c13b5284186768c1061702204185558fe063e66173297c0c292413593781870d83c6c14360cdb19c0c39041ae21ff09ec0c249c780221809ac0c300416360cdb0720825c43fe12181872d82f6c170e368184a88394414120ead04d687f2412920d889640c386c1435348184358380a49030ba504c287cf41a31308185d2823141a0a0ae49780c2cc41c81370185d2828e411b13b0186c4826441c81330185d2838e417313d01850485e9416c60bdb061d87dec124e3c01060a82a941d4a0d89040982c441a62082d05a44f0062f4a300105b14d006170208890719824cc14e5300184e982f4c1025) (ReplayFast.packedGroup 6 0x86b06f589904608a31a097eac31a4170137d5848e833b24fab17a5060a82dec11f60e1b044d8ff9412b6095092eac222466a20ab106f84c75619e63e9506f84fb563f9a0cf4976ac7dbc16de26d58400820d43faa38d5074a8355460812cd5870e8397419d924d5874a82e0271ab0dad041a87f54152a095506764bd561b5a0d3d051e833b276ab0dfd06e74ad566f2a335599388392a46ab083304394f55610262d558416885526aab091912aac378c64e2177294aaced2410e53155848882d2242ab08ad05564f95616c60a1b058d8386c1e360b2704938f0e244ab0b3d06764f1561e360926962ac289c1025345587668333414ed3855870d82bea50ab23e505a44c15614120d890fe483c4414a1379585d28358c11a6282095cac3bac1bd60833049985dcc40220c69068c4e6561066081a94cac298c180a0b7890cac2f4417e13e95859985eca5d2b09b10fe8894824d2b0e5505c04ea562ffa17d8954acf6041c6a0f1b06034f2561cc208611fac8e7c41701389585bd823ec19f60e1b044d82a6c13b6095b0fc38da02562b0a090bd28322417220e5104ad8f98411363414948ac34b410253115843a83154642a0902970ac2d8c12c60e6306498a8561ca60812990ac21ac10661f4b066588482682b08fb06e283052702b08eb0fd14a056101232e11ec04805615a60b3e9ff2c300414120a1b04ed8ef961c82091106c44cf9610860cec91f2c20b410253de586048358c1c8a330104a74e7963eb60e1b053d4c79656821ff090f2cf39410013ee58400836b41ac617f30b95833b46042087d1e72cd6241db12ce586d68358c177a17bd05014a3963e6a17b49872c35a41a3120e58499823ca7ecb22e106814bd9613660bf09bb2cb1042ed52765844d85e1a76cb083315b2c5dcc12313365840083024174a0dad06b18f49418ca09651f928fa941d020be10bf087f84182e0a0117d2891942f5a0a1d053e8cf2248cb0d6317a4820cc2ed608630509893225f4b31a517a4820cc1ae6177306f9821ac2ed61f9905018218c51921f8315cc4c6961b5a17ad11644fa9666a208730739820cc3e66086b0bb585fac3f46086306d68358c57920bbd0509882962f860de29f92c20041b5a0ea904d482e9c66a20dfd1b50831ca7a4b080106d68849412020f010536835b45971212586d68358c698a31c513e28bd142f7a087d0fd6839b4140638f90435829ac1066093305d9837c417e209d1113c49f1610020c090bf087f84182e0a010580892a459720afd11f088022638b08010604836b41ac60bbd17a285f843fc20a010580892a458122cb89a62c20041b5a0e1506808220418da096d19ec4bd16100234d106f882fc46f0a09d112548e3e415fa39f105c085c843e420d2114248370c408a3245041985fcc688a0ad89922c358c2ed6086305098eaa2688b0d63077983bac1632304584be8378a408b0a030535824cc40213785840082e941ac6380516428f2145872258906f1881e417062fd90fa0833046cf20ef30b9582c6460420859050188a1668820bf29e42cb5e418112c8586b188724560a0d1304cc8b3441de6083306c585dac158a0bb904314ac1618120ba506d68358c587227f90419821cc1de617f30b958206c11120b1906768c0841a4a0cc90764825f413b20de305ae8314a700b23791afc8b0e44ff20833113c829f451f127f985d28358c1716176b05728218c164a32509afcc20041b5a0d6306898a3e41066096b0bb58218c17720a1d05a18a3243fa238f91cf8880241a420b809c7cc96e47eb128f98604836b41ac608730775889e411120de30bd6833244a61237986048d5e45af32f0914844d5e6174a0d63161c896241bc6207905c1889e46cf3083305c58f5c415ca0d251b64489e618120ba5043985fcc2e5608891810834947f61207985d28218c2ed61f6b0475820cc14660933043987fac3f1626090572496e610020dad06b183c04110222b905de85ef414060a6b049982ecc797122b99a688f2e61d620df0965cc20041b5a3239070a8a8e410020c0906d68358c150217e10ff08305c1c120ced1a68894c42e5608ab05f8820cc12660cb30bb5837ac10c60de306ba8c3625473090f1fac4c8e6121e33d8911cc20cc5b113c3986c98204a58730c0905d283bac2fd608330f9982e2c1ce6331897ecc358c2f060e130fc18c2641c6133d98400830241b5a0d63106c83a042fc21fe1060b8382419da34d1129885cac11560bf10419824cc1966176b06f58218c1bc61783186cc7e0c1c6120d99aac8fd6610020dad06b182e043fa62791041982ef42f7a086b05014d56610020c0905d2836b41ac60b1505cf8c5a4633239991d54820cc1dd60de305928ce6415ca17890fa28331417e20db30bd9828cc16660b7306798ae663ed20d1899ccc5e2c3f160a330499835ac176632a89cccc5e0c1e3d29999f848254263330c0905d28358c7a321783070987e0c61320e3105f8826cc176608330499821cc3f163318984cc3024174a0cb30559820cc146608730bc58cc6611120d2505724f46618120d63130c8378c1dd617eb041987ccc13660e731484837c24c330c0905d282c9413fa2be905f8826cc176608330499821cc1de617f30fc5829ac11120ae51cb48280a57d30ba51774820cc2ee60d8b05c5821ac15ca0a0305dc82b141b320d189774c302410e60ef30bf9822245ed225890501886c414d60cc9049983b6411e60b19054c834625ed30c0905d28e5a415ca1f8b049982ecc11e60df106648a4841db13969966883a441db13169860482e941ac608630bb587dac11d60aeb15a4820cc146609330f99821cc1de617f3077582acc17961f8b053587ecc1be226a904448349419920ae518d48378c13fa3cd105014c6a6174a0d6305898231416ea0e309354c2f441e3d3aa984d9825ac65530bf105e88374416852ca984008d284170124a986d685eb43f5a086d0636829b44a92225113c8837c417e20eb1040083024170217e10ff0838244a622a2906218210c70620e310775820cc1965)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd189781c39a41701370391968cd924e070d630b9583bac48f9330384008302416a21f51043c4d40e10c62d1d043c4e40e12b60e509481c2924583a09509081c211c1c360d469701c2e94150a1fa29301ca7842e553a038400836b43fa60ef30bf985cac19da176905b482e04163221e49001cdf5414053ffd8fc1829e25ffb0c0905d285d2456e13bfd86d687ecc71a21f33052e82bac3f4535fd86d68358c13660bb30fd9820cc12661f330b95829ac15d6207d0fd14cbf670ea0d18917ec200418120b510ba883bc249fb084304eb4e3f6174a0965047885ee241fb0ead04d682cb473e9377d86d68358c2e560eeb195e4cdf610020c0905a887d442f71357d86b18242c1a160833051985cac1dd61f6b123e4d9f61b5a0eeb06f5820cc1266176b04558218c717a1fa2923ec8af41bc5387d91508276a50fb0ba5049c8386240fb179306e1890c4140537bd86d68358c14260b8311f68280a477b094d0baf4f6f616c60a27045388b724b7b28ad0596880a2537b0ac105f84c6f61b5a0d630539839cc12661f33045585fac657b2b11067648af61b5a08630fd18310c1b860cec9c5ec310c10460cec985ec20041b5a0ea906d48263c7679273d84168364a767b0ba5049c894f2667b17a505b187dec124e34dd060a494f64c7a0ba506b1899741bc63a5d04198249454b9263d900e8c0f2747b20e105bd4a8f61ac608730739820cc3e66086b0bb585fac53620902981ec218c2f060b0e9feec93741ac52fdd86b18344c1c2624489deec20e417b20ddd0bfe48f76769209029eeecf0741dd52ddd868188a142f3125dd84798386273bb0c0107288a1b41b220e409f6ec5e94154a0b91060a88db41ca12add8521820c4463922dd8ba98204a79bb0bc306f14b37614660db29a6ec5f14102524dd843585dac1a060a1304314837619c2176107204bd76124e375d91f28ee824ebb0d49060a4ed761ac617730479833cc10660933059983bac14d60ceb0481885761a0608630fd185e4c64a1265d92b683baa74bb1773070c4a9761ac6088b0775882941bf12c5d850485e9416c60d490fe28a4541559205d85d283b441a620df705428cc72773b0c0105b182d34515a0e4104988202460da1f5b15a0820b41c360d2d162a4ba7617220d889b4ec358c18aa0dd507258352c106609330775829ac1bc60efd04814a276144e092706938386c1e360a9b062d82c6c3fb6251c998ec290c463b0863063c8b4763ed6351d85198342a4a3b0c0105048394412a20d9105c88ef925c3b1ff104048987618020e5104a882a8413820e409e0ec20cc12152c1d84ad89d941359241d860087fc410120c7117804807619d60b330679838626fdb098505d249fb614d625ed049982f0c702923ed852e833b27bdb0de316f6cea8419d935ed84ce820724bdb0d630435829ac106609330775823ac6bc20de29376c31545ad93aed8bb58984411d532ed85d28221418461fa29676cac8469db0ec311d0493b6141217a51fb083c6c19b61ff10be482f241d5a0c150fc382a6c19f5236d847d8226c12b52d6d86ea8bf441a95256d91c48386272db0bad071a82b742e69216d9ed6830027cdb175f054687d7a6cdb0a09050d82c6c1c360f1b0fad8261c17b608091f46826b270db179d05be4a1b61a2209509836c202465c23ba09fd6c3004159a08090ff883ab43f8217710606838d27b5b09c10be0829626b5b0a0905b18276c144e3fe506c48204c12a2093104168d222755b0a09050d82c6c1c360f1b062d82f6c12a20b1106c44a2b614120b63058d880a41e360d2d05ed8249c774223e506c448cb6792a08009e96c20041ac22d8c9a96c5e942e7208669c96c5e942e721f969896c2004181217510fa8828dc166e3a2d9f06827e2545b0c0905d28358c108a0c1f056982b92485b0cb904bc4e0b63eb60cdb076d8386c1e360a9b04238289c170e0c27183a4cf363ff60c0705038386c1e36089b04238289c170e0827183a4fb36174a0cb10712827e24d9b08bd05ea4eb3610e60a730419824cc2ee608ab1d9a83462499b0deb1bca4e336636209029466c36b43fa60e330b99820cc12661f330bb9821ac1bd60aab068c8de546a9b0ced048e8340a729b17bd07014a536175a0c9b174682a6c157a0cbd072382072749b0dad06b18378c12fa17990501829a419fa0cec9c26c2004174a0dad0bb68345c166e377505c08289415d20c3312c68f63614660c8a96c6c29841701358d9646896361b5a0d63044182a0c1bf1218d8474825e27d1b0a4906c44ba3614360b1b10148386c1e3617c704938b85477412c8d9db28222a691b08bd056f49236160a0ba49c46c20041b5a0de905f482e043fa61733041987ccc2ee60aab1d9a8e9d27a1b17a5059c85ce41c9d250d8bd282ce41b6d290d840082e046bea0c329f06c222c19160833051985dcc3e563b35048c4883610020ba50758832c4170225210fe9824a458e9200d8fe9838cc1066093304d9829cc6ee12bf5848c88e2447eb0c0b044587ce413f135f5851987fcc659139f586c4834b447c931f591ba8200418120ba50bd282a041d0217e10ff08305c1a2e3b35059c87cac18ce0a330574828943fe608d897bac5ccc170137758bd282ce4145d3b758bd282ce4185d33759eda8200246eb0801060482e942f4a17e10ff082ce418ce0ae90512824646e022dd10bb94e9d6476a0d18953ac26cc57c226b4913ac5cac666a2c75841982f445ec92475845082e0270eb0bf1143acfa5419e5307585d683334135a0ead170a89ed6197a0abd040e4aed61d9a0b31040448ed614d20cec9edac7f4c7dca0b809adac30244d6a25d50439829cc106609330bb9838cc596926b584d985ecc10660b330fe9833cc596b09191a5ac20041b5a09e91f108c2d619da30e505c04fcd61be20bf105588ba524e6b0e7d06764ecd61b5a0e3d112a4ccd61812172b0455820cc126609b3053989752526b080106d6821841cc20b81165485ccc1c7a0b3d191ac7ccc446b0aab06764f0d61ac6172b0455820cc1266) (ReplayFast.packedGroup 6 0x801052a833f47d96090306ea821ac2e82083314c587d2c3e692e1b930d8d86e4e563d2c930dc36b41ac6241b053e828741bc617931a0dcd52c1b45241b86d6833b415561f330b998f4b27fd70d6305098244c19e927eb86d68e8ac76d6396b1f75833b42e5608330435825ac2ed6090311d58d0aa7dd70dad06b18b3ac7d9609030fea831ac14d60d5d1ae54b3ae1b5a0d63072e8297411fa1fd506f182d2c14260b3306758368a76d70eeb06f5820cc12660e4b0435822ac4ad7348b04814e5ae1b5a0d631e3587f541c960b4b1f65820cc1666172b06758a6ac19d93c6b8400836b47f560b55072e8fb2c4e5624d5041a4feae1b5a0ced0b95820cc10d6090316d588eae174a08851fee4b6ae174a098518c1496ae6d563d2d19954a6ae11fa0a5d06f185e0c1b452eab877a829d26d571fd30719820cc1266086b12668340a79570deb05558d82a69570e4b06a58fb2c106609330b9583bac14d6360a9b95cf4b43fa9272b8fe98bf2c1c652b2b852a833b26657080105d2836b415a60d031fb28eb2410d608330fe985cac14aa0ced1315c26544d293a2b86d6829f41c3a0a1d041a89e2c7d95342b85d28358c1bc631830bc982a1416860da297e5c20cc1266086b06f58cb2a57970ced045588f2e12660deb14c14b72e14aa1fd49ae5c28cc12660d6b04758368c5c06398a9f65c392c1a960833049983bac14d632cb9bca8240a459720d304354f32e174a0ad314658e7c47a5938cb91388874a51970dad06b18c92c7296176319a589d2e19da318311ee85caa66970dad12a58287410c6354b906985daa4a973bb11e964e52e1b5a0d6306f18ff741066172b1bbe833b410c63de11f204c92e1b5a0eeb06f5820cc1266086b0bb5822ac68620d029025c860465c21ff097c5c375466aa0de293c5c358c1c960b4b041982ccc1dd60ceb06f185e4c1b45398b850982d0a531708010481821ac10661fd3066582e0414420db49545c27241111328b85d283a14174a0985077b4d22e1b5a0835166a87f5251170dad041a87f54172a0e5d1df08312a4e17176b04758ac2e106609330b9583bac14d62e0a9a85c2824175a1ffd0b9687f24667a08991dee4b82e1206360b86d68358c1dfa0cfd06f18f90419d93c0b85f4833b258170bad180582d8a48170a090be38ffcc41c1300b87418260c14c53ff3850487f1c184e0f1b054d82e1c1db60ead0be487fc25be70c01050482eb416c63f61078d8356c19b60b3b076387f1c59da1ff10404831c42f920a7106e485cc41d5a17c104c38361c1c360d1b0b9d826ec144e0abb040983964193229731ab9c298c1cc60a9d07614a5ce16c61723052987fa418712e7397c0820226ce70a09042482524101209ad13d08336a78e70b3f0bd28d1ce3f0a0e769239c37241b113873862a886ca50e70a0904248a40a40e70c0906b1837541c960833043987f2c1dd6088906f185ec412461ff492d9c5e9416c6289d1fd08f34a436727331b4e4face1c360c5b130e4dace141228150ff8831244c3a0b6304ad8f984113609931d704e2ce1dd60deb0419824cc1c960e331b99cf4b44da9273395aa8375276670a1b04ed8ec02666717a5046783b143e5d2d33840082e941b5a0ad30681821ac18d60a6b0419828cc12661fd3077985cac17e60d4b047589b4c10c61fa3058e8bf4c1c2a091506ea4bf4e1b5a0ced06ae87f0c7eca0bd705f38f4b27ba70d1f049f828fc7da625ed04be839f443a7318304814fb4e174a0ad312f68340a4da708010604821642f320be1078c4f34e2f4a3edd060a89f5411f60d91044d8e40a41a73af11e964fd4e130e2c811e214dd4e1a36091a93a9cf604712a29a3078d82c6c3f760c7b04fd85fec180e0a4705a387f1c74a60d0f1e218c1d416bd3a53850485e9416c624e315498204c1d4a0c1512c98ce4c1b0e1787068d8226c12f6095b04128392412a133938504826b41d5a0d490b968d38a4b270a090bd28ac54138a0d8904ed8386c1e0e09870616826b255270c010bd282d8c18260d0f1e21826b4132620430649820b4182a09db0f928386c19720d9b062d825441c220f1104e082f041b821779140a8984c59c60ba5071c8a84a4c27083d0b9a8d04254270ba506d68358c3e5e1745059f82b4c5fc60a83067b83afc10d22adc97f1c2e9415a60d1f11f182dbc197e232291f1c290c10c61f6b0475828cc12660bf305358b394464608691ef24db8e1a360ba90bd482fb41b7608c71d4a4f38e1d860a629671c938c119d34e395518362249c72563187189d8c1c1d30e39e218e774135a0c5b1c208810a4ec70c0105d687ff43f0209ed05f68b58e1d7a1f950b9a4958e2f4a0bad05b187ff410262063075283054178a3e6107288e77450da0d9104f682fb41c1e1f95075e83b5412692063850485e9416c608130752834b4182a0ead05e28261c7cc20e1b07288276c5d3929a385138349c1c360a9b062d8261c3fb636809d51c36c43ff12aa384ed820941c360e7a9e51c36b4514608630fd18310c5bc128a386d6824f4187a0cec9f91c8bf41d2d2f2391de85cfa6e4708010418829e419ea0b4106ca48c8e6afa338306b188b0c1066087307758206c4e060de30fb5823ac15d60a33049987ccc3f561f8b053587ecc14063dc3057383024174a0e7719a88c10c15ca1f450444824b42f860c529ee1c200418120ba506d682d442ea21f51074b88bf413e209651c7e8cc0c163a086906be48b0e174a0df305c585eac10d6176b05018218c3f460c4306be85d146686254304348cdf266870801060482f843fc2086905cc4950e1ac60e7710a18d9f41bc5214385d28358c457a1f93045582b945487093305398cd4244870d1b0b934f10e130e1787070d8226c13b6095b128e4c10e124a0ba49021c282416c6082d04c98fb741b113b838bd287f144e79338386b18c60c188608630bb58960e10660eeb14c1c3bf41bc5318386d68358c59060de30775837ac106609330bb5822ac47da1fa29641c36b41ac608fd0bc9833b44c061fa29041cf4b412d2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd0bde832fc148608630475824cc14d63bf7060148c3e1b5e0eaf06978843a6a1f080106d682aa41b52205d05874843e77ee2e3b1c078c83c4fc20ad7172b8f8ea641f0ba5049c8d03c1886265a9a07c22bc1086265a9c07c30241ac60845052282dbc125e0a431a8149fde6cb60b5e9dfbc7ed450e52bf78bd28396c1d761f7b0628829641bb20c149cfbc240c4eae3dc90435487de7196363a9f7bc28242f4a0b630556835241492082d060a8f35c1d860813047483294485928f78600825c413421fd906d24bdde16c61f5b066d8ad041c360f1b05a98289c6eb92d77860082824175a0b63040487fc412620d31052483904135a3ba104b88261c1e360e1b0bad83b1c3f8e223b04ed826ec1af60e631d1b823745dae0be306d24aede14121f7b067d83c6c15360cdb0fc38b9ca736f0c01195b8fd841e360d5b066d88cdc101233570bc085cc2656f0a0906248352460d92cb785048acdc1e3620a705248202411b60edb068d82a6c158e0c271e714acde1d8e1fc71e7148cde18020bad05b182c6c19b60ec70fe3888ec1c820809053182bb415262fc69d1bc2eb4786e0a63057683b0a786f0a09111d8b71c1e36080905248829a606f0ba50b928fb5a7faf0a090be387f1c184e0e1b078d82a6c143609db064382e1c1db608090ff88292443af274710aa4fb5e125a0c52976bc300410121ff113a38df1c5eae0aa10fec4f35e141208db066d8346c1e360abb05c38256412920aac97abc30041342177093abc240c18a6399504354cd5e14120809073c8298c2f8e0e1b1cabc286c13b6241d06c44855e18023a5705044b95e13862c07071f8bc5a74af0e7106b88362413b60bdb070d83c6c3eb60b1b15da8390260af0a090ff887d6c1c3609db07038341c1b120e750596834327b2f0e1b068d8261c150e21549ccbc300414120b7b0bbd87dec1c360d1b078d8286c13b60ac7066d87f1c10121ff105318bf1c1c820c7106c4834c41d852f179d8b8c45a6e2f0809168b87fc2762f17a51c8b85f4c6d4d2317920e834c41b112d17928b828226a2f0e7506864945e6e8e35809c8bc7ffc187d29178be982cfa622f0d3f1c73836b43ffe3ec715738205c6bce0cff04e68233419be0bbf045f8bf9c19da172b04198392c6e652fe78400836b414ba0d5d19938fb2c3faa0b8105108c4526bcf0dad0fff8e96c14ba0d5d0fe18fb2c177e1f4d066f8cc6c3fa92ae785d282b34169a0ecd10d38d96c4b4e1f5e9c73c282416c61fff1ad383734179a17e70547821fc2fc63ec705568261c1b0e0b87070d8346c1e360a1b05638336c3f8e0809040083004174a0dad05d689a9c1afe223b1e438298c18ba0aed046f833b45f8e172b072082c1410660c210bb98392c484e0b809ad3c343c634d25a784c2898ea734f1ff11cf283812634f2aa71b534869e6cb60bde9f53c2d8c17c62d549b53c2cfc4d4f0ba504428881a554f09a315638fb1c15ce0b5f06d68a49c14ba0d5d1f658dcaa414f17a505b187dec170e0927060a8be84155933278400836b414ba0d5d1f65837542e821fd49493c36b419da29070b95820cc2ee60e4b04358240c174a0b051e968909c4daa288a9213c20041ac20835076083462404f080913a387fc25f8f0b3107614df1e18020a0906c485dc412620b5b1ba9839025b8f0bad0fad83b6c1c360a9b04238309c68753ec786d685ccc4e561f33052e888d2558f1fff1e438861c1e360bdb0fbd8221c1d0e0b871523820243fe23347061f4dd1e14e2390693a3c300414120d711a834cd1e18020a090bd282d8c688e0e410638835c41b122147852483124155a0c151323c2d4c11593a4796508378a548f0edb19c382a6c197a0c2707314d11e141217a505b1820243fe2093106c482f242f920c1505568264c1859338785d687d6c1db60e1b054d8211c184e081d055e8398a430f0bad050d8326c1c360a9b0be38391c4f6a0e629143c31d47b013c878fe3888ec197a0e629243c2e94144a09d89443c300414120a2704938349c1c360f1b054d87d6c16361fdb040487fc46a0f0e4107388e41e12620d889483c36b41ac60ced130385cac2f2623dc9303c36b419da0b2312e487caa440f08231b1d4f01e1caa1fd49603c5e941b5a0d63048285f943f0a0b8517dd833b42e561f2b045582aac10660a33049987ccc2ee6090b06258392c1b96086b064582dac14e60deb0b998340c120617931b1d82004174a0d63064b82ebc16460de304628284c12262d7b05ef8c5ec1df21fb11781838625af73d2d041a834644daa0e6905ca4c5ee13aa327b067c838641cd209b906ca833d41b7d327b840083024174a08790fdc8330417020dbf06f4830c47f77309b04fc4beee10020dad06b182d8c3ffe0a5d05ae8240c10d60a6b0419824cc3fa60ef30bf983bac11e6082305278325c1afe0dff0bff833fc175e0e2306918386412320de30fdf839a410d23d2d060982d3417020b1905ef8288418ea29a3056c8204c1c5e0d2d1fa983ab27c77270b0fd14b8ee110a0ba49b1dcaf6c1ac5263b8fe182f0c50b52a3b9fed82e9264770d710720488ee175a0a470fe38d0ee103a0e63054e8298a5077081d070d8211a4077287504f84ff6e100a08650bfc4df6e1a4617f493edc2e941e0a09f895edca16c2ec62e5a91edc358c63b6285b0bb18b96c4e1624fd04314c76e1b5a0d630bd68e32c2ec62b5b05098244c10c61f6b0475833ac1466093305998292c17960a6b05a587dd412060b95072e8375256b70dad06818fb4c18d60a6b0519824cc14960d4b047587e8c1aba3608972dc9d2c1b59365b85738ba6a4cb7270b04314e96e174a0dad067685cac1066086b0481826147fba3182942dcc92c7295305b9dcd83bf466560ba51db58221472953b9b8400836b47d96272b0481820d43faa086b072a820cc1702172b04ca833b25d370a3f1b4dc2e94167e0ad312d589fac49360deb0499838cc7a59249b904d8b86a71370ba505428f32a61370e2504444826e1b5a0d631b0d8297411fa0de305098d06a6637) (ReplayFast.packedGroup 6 0x7ba1870f83c7c191a0c9ea5d0c30241ac60889052285ebc1dde092f294085ee29b430ba519778e45c127276a0a2d0c5e94576e297f060a824c45eee0808a8d0c300412e20d71055090904bf02082d1bcf5da86180217a52b9085e04126208090fad8236c19b60e1b068d83c6c3f360a27041d8396c3ef60c15205091286141217a505b182f8c1d4a20a704a4982862f220c50a050c2d8c1026082d1ff282d229e43174315908364aae430a090bd282d8c52fe1fb519ff9188417c628ff0b918e65c596e0c150698832941d4a08090fad8236c19b60e1b068d83c6c2e7617bb049d82aec10f617471053832641972094919b7886328c436c01062e972043e6252213910c5e3cce0152218573824fcc84142218bfa87f2c1056083305198392c1866372ab210c2d8cc042358105b883c6c1d0e0b8704938f552c0430ba506d68358c8482379f06099670416da0bbd051b8b3941d5e086b053583414106609330fe9823cc1a960801063a82b7c484e3d2d05c0839547ec959c1856b825bca38149c1843c8affc17f151c18400830041b5a60c1070a82454162a44c10451835c41c820a1b10c38386c1c3e0f1f0fad85f1c1baa080934608252c1da20d83051982f2c11e944c1ab40820241da27380b460c9684175948c1872082ab445420a1ab060c923418020a0905b19650418420e412dc08286c11460e1b1bcf8861c3eb60e3b065d85f1c10120ce905318212411260d5905af87cbc9c82086904675650618025a4106b88390414360e1b0be39c9043e5e52812720c358c72be3d2d1dcd834641dfa2554ad20c3004b7020aa138205c90611460e63065e82d7a84830b630698820243eb608db070d8346c2f760a27043d832e410261f4305bc5c1061412568104048292410925f8186288316c12b60e1b044d8321c2f0e2154bdc0c31d416bd5b8186008390477121770b9c0c20041b5a0e15048a82c541e3e0c9f20c08387c197a3fd707318258c13860d830bfa823d4a3031fcb04198372a83030d6306ea881cc1c963ecb04298f722ad030b630fad8336c1c360f1b06438289c170e3d54a940c20041b5a096907348a102b9030c0105b187fc43eb60cdb070d83c6c14360e0706838321c144e0b8707208204c105a0aad0456839d411460cd5058659c0610020ba50bd2836b41ac60b63055483aa41b520ba706cb82fdc131e6a010f9887fc43eb60cdb070d83c6c144e1f7b04098305418260c250582838642ee608f30419824cc11160eeb05358e3341bf16a01860482e94160a0e190bb9820cc10e6088b1fdd5b006175a081d1ccf8211c188e0a470723820b41c360d1b078d82a6c3eb60987054382f6c1936080910eb87fc257ff31e104854cffe175a0aed147f8e67c2e86082d18ff8ff5c14c531ff972f8ac841b263e55059385c9c3e4e0e1b068d83c6c13b609c7046d8dc5c42be0808947fc28242f4a0b6305f18f0dc12a60e53060a87dec19f60f1b054d8336c3f0e0809052482ab252ff0c01050485e94175a0b631b398aedc6cda0c1507208bddc10121ff10698829241542097106b88ee84135a0f1b04c38361c1a760a47076382f1c1c360d1b0b9d826ec1af60abb1b5f82bb44476095307514dafe175a0b63040e88e8419d234ed04498356417c60899147b827745aed30bf84238391c1c360a9b062d87d6c1936213e959fc30042f8e1fc706138386c1e360a9b050d8396c1db6213f87208ab8418a12e3f85d282eb416c61fff065e83b7411ba0cdf06428877c1c360e3b065d85f1c19d20a6306c18224c1ab20ccf0ba2821a414f2090b0685820cc14661fd30fb98f4b41a3121df860082d8c1436099b0b9d826ec2f760d7b0720822e446be17a106288a3dc14b60e5b044c8346c1e36093b055d88e8419d2089306ac48d7e18020d9105508e69c1b49255f86c885e8272bf0d63071988f2c4e55215f8ff889d1c1d452e5f860085f1c184e0e1b054d8286c138e0edb072087fc41ae2097107514a17e197a0e630fee85f1c1c3609469bcfc2eb416c608131ccf8289c124e0aed070d83c6c198e34ec9ccfc300416c6081305138389c124e0e1b068d83c6c3eb60dc7058d8d60444761ff1191d83a8a713f0bc10fca4a27e2e860abd04b14827e17ba0d349f8fc2e942f4a0b630fff82e4c1d4a095304178a91c1a0a2fc1066f8f4b415d209190bb9823cc106609330b9583bac14d62e20990fc3024174a17a505d682d8c3ffe0ab91d7787d0c11860813040e839d416a60ea504a9820bc548e0e6318508bf0419be0add044483834177e0b051e9682ba42f622bf49d77c2de4532a0cb89977c5e94655e0809066d83c6c3ef60c1504878a5bc722d20ef8bd282d8c1d4a1f250409832e419260b7899b7c2eb416c61ffd04ac829641d26386c9cb7c37641931296f85d28bddc3f6a0939068f824fc12de2a6e9d37c95ac1a052a6f856b8d96c450e0b5e9e37c2824175a1ffd04168252440de386d052c481be141217a505b1820b41292081304ac83a94193123af8bd282d8c145e0ecf075282c4450a929af86d68358c2e560eeb040d89dc419d926af843187e8c18862e569957c302414120ba506d687ffc1da20931069882124409e0b7f0fbf8205c106e0e8f06778267c19fe0aaf045f82a14148608630bb587dac11d608330519824cc10e6088b0fa58332c2e560eeb06858292c17960d2b0fd587e2c14d6088911a787ed4659e0ced13f08d73c118a174506be8a5c26b9f0c0905d2836b45ffa0e25041182b943ff21f49046485d7412ba28e49967c3074175a1fff043a8337c12a20c5b052d8396c1c360d1b078d8211c1df60c07040e87e5472d9234f8fff8e53c4fc23c491f208fb52729f0ba506d687ffc19da324f066f824e41a0609031c4d8b3aa649f080104ea89f8443ee0d0317ee8fff47fd60ec106ca4813e10020ba506d682cfc6a1e230f05428e23c431e210f070a82c541e3e398f85218218c73c208f490c7c36b41ac61fff07818320c3ec60ebf043187dac14660bcb06958923e3f9a1f749c47c36b41ac6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d4984009e1241b597549860082dec3ef608fb070d83c6c11360a1b066d8256c427d61498400836b43ffe08090fad8236c19b60adb076d8386c1a360f1b044d82a6c14360847051383a6c10760efb072d87dec140e0c2730248337cf09320831e96833b412320d190bf48bc0ac0930a090bd282d8c548e4789060a87f141c924b09040951e26180217a505d682d8c1dca095304098a27c103a68c105ee832f419260d351c4f82d22cb1317a506988271410121f5b046d8336c1db60e1b068d83c6c153617bb07038341c108e0a27043d87dec184e321f060a52a263f6a3917195b93bc2c5130a090bd282d8cf3e20b45062483524138a0bc50fe2820243eb608db066d83b6c1c360d1b078d82a6c144e0ac705c38309c10260b9322848e45c18ea32b6b584c9c2c4d5d4b09860082eb4548e1723040e82af412c61f9d042e820841a6a7831072051426b2122c5d1c8b56426722e0ba505b18cadc155a1fb50729917c493e20939040083024e4125009064082a041e120d171b2d8339ae413080105d2836b41c2a08ed0bd782e7c10be095f064f8387c169e0d2f13768e1cc150a097d16995402612de080123f88243c9fe20e013bf853fc6afe277f1974d82d7aafe30a3721f8832da8fe30ba506d687db417fe0ebf0767836bc150a3dd2a1f8c200418120ba505a88234411ae0a57054288f6a8be3357305d65e7c69b42755121789cbc293e341f10fdf87d7c171a173ea0f8dbbc417be0c8d06df5bbc6131a3e6ca778c5e943f6a2bb7060a8bddc50e60808ad78c2cd41c6a0e9d0fca5cbc62fbe0b3f3178c2a343fbd42f18bd299e44a962767106b891dc4182a391737b8824c4101208db068d820ece6e20b6329b89124412a60812b7b8c2d8c85a245310409820b49e6147718fbd973441e360931066d82022e6e30c751dce54dc62f4a5971075290b44126208090fad8336c1c360f1b0fcd8396ce961597185b187ffc1026453104988202411b60d1b041d91244daa20cfebb38c5e9416c61ff10fad8236c19b60e1b068d83c6c1436099b06bd8381c1a0e09c7041d82b1c2e4e1f7b05c383054184a391717bb87ed49f626fb10409914c4105a53b0b7d8dfd4416c54fb185b18270c12a608130609820b4155a0a2d040698ec4a763093118aa58ec618020e4130588358ccda272d127689cac41a6241b105618364c18fa27e13d588340c4b06086aa0d8c2e942f4a0bad057682a8c3e4a5ab1051c837f4f56339f706b156ac63f9e0bcf05c6838bae5630bad05a4932c415da0aa3050287e442f414cb1b45882eb2e96309113050552c6144e2887070d835c4b1631f5b0ff85a2c6103a0ca30bee8957c1b4960b1841693cc43fe208db112199cc29e630c0106b88283491816731860082eb43eb608db056d8386c1a36089b050d83bec140e0e41046a98744103a1f95066e834d28a630c0105b19f7443fe21f5b046d8336c1c360d1b078d8286c2e7609bb0bdd835ec3e8e0a27043d85c9c1cb60e4104099d0c43ffe0cff0fff90f44e8626d50a618c7c94197174318600820b4b06262513c18c3a8418a15831860082824175a1ffd042482c4411326251066a83a841742081d0bfe87f641b4a39a7045c8330c1b26179d0fbc54f4619fa0a55075a50f4611aa6250bee8c300414120d7107208286c16360e1b078d87d6c10120a491c8b8ee8418ea5ad0b0e8c2eb478220d35054e8327477054ed185ff83afc171a09deb368c307c16de0b8d053756b46167e6ad18bef82e3416bd72d184ff82b7c171a0cbea168c2d8c12a674d0ae68c300416f637810fbd5d3462f4a0b632fa887fc43eb60cdb070d83c6c1c0e0d070fbd83054fea30b531a8b57d4618020a090bd2835c41c820a1b048d8386c1a360c5b0fad82dec10b60809060a821241d4a60a0b6a8c22fc171a0cdebaa8c268cfd223916b2a8c2eb4df426f9107318298c153a7651040e54546180217c706138386c15360a1b076d8ce02eca30bad0fff9a3041cc61f43056e82abcc4a20e1b0fad95142c4a30c01050d8381c1a0e0e41073a835c4161954518600828242f4a08090ff883b4410920d7107208286c1c360b7b171f83052df230bad04518b97cfb22081cb3c8c211c148e0e47070d83c6c15361f5b05ed8326c404d43918fca834d2fb23174318ff8298adb2317a505b18336c5b8e0f1b04a988582f3230c8d045f56646175a0b6304a982d4c5b8e0e63056e83c32fd230c010bd282d8c8b421fb53c4885e04126208090fad8236c19b60e1b068d83c6c3f360a27041d8396c3ef60c1522508204c8923082d18aa5e2462f4a0b6319ff9444417c628ff0b918e65c596e0c15069883a9416a608090fad8236c19b60edb070d8346c1e360a9b0b9d85eec144e093b055d821ec2e8e0ac705c38829c184e0c991d778f1bc7dc23ef6a888dbe841826082d05d2824e4f4216e1185d687fc4b902283b0fad59846195e0c8d04575e846d8020b63062e97204e4423fd70f989a3041b0608930fa19604298230ebf064685efaa82317df064687f7a88230b6f064687dbab0234811056b9878290230801060082824174a0dad048a834541a5e0c85063a9ee841ae20e41050d8386c18b61f5b071d832ec130e0809067482ab41da2084905168356418a20b4f0448821a42e8a09b5053c8f074199561e18573831d4ddc2093f28705bb8618020a09247083904a34208490588820243eb608db066d8386c1a360f1b0b9d85eec190e0a27049d821ec158e1f7b05c382264115a3ef6a470c286c7b2e091aa870c300414120dad06b182bd41ae2248d07208286c1c360c5b0fad838ec197609870404833a4155a0ed10424828b41ab20c5104489258412de56610bde87ef464822ce4a4b0c2e943ffe172f052687d3c1c5608690ba2828cc1a160a78ab30df18414c208cf0f978395410d20de9068c832842ee6083304595f1861b5a08cf3430839f43e5e0ced1caf94a042e563d2d111c5a18610020d031b55829ac7a5a0b810499831a46b916fa185b18204c6f3e0927212083c6c6b01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b08b302c282413b60a3b06c483004175a0e71059687fc460ae1f5b070d837ec1c0e0d0704e3839d4121a0bdd240283a8415a948058bd2830a465425378b002c200418120ba504c08360416a208d10584828dc166e0e01046b8275c171a098505d2824e447b543f98504831d4450e2815102583c6c16360cdb130e8dacc18b624ed1070527e618ea3f61078d82c6c2eb60cdb04fd85fec180e08090ff892be48df30c0105d6839041b425af0a57cc30042f021fc11cb6838d41daa0e7105b889d1c70fa3facaa7cc5f7c14861f2ea27cce55c141178f9850485e9414e21f2514445c3e610020dad048a82c54193e0a8d06118cbb46eca17f4abbcc2e94183e1f6f05b782b4c151a380ea5bcc36ac3eb97379932382d8aa6f308a5055158de6174a0a250be75f5e614120ba506b1832241712628904698334c15a60a6506b285d9411ca0ce52544988a4b3720cb7060f82ffc13fe0c4f064b8257c1bc60eeb06f5820cc126617730719822ace0f20bdf343c8336c1e361f7b063a85e94656e2f77060a5a1e610120c7514395c1e613aa369b0bd2927c4a96247712adc83054da920baf0698820243eb608db070d8346c2f76087b1e968346412321fa91a5a825e498620e2eaadcc282418920d490724989a2b373522921d4991a4147e6c39331c99ae4ed727ab9068b9fb6413bd76b985d39fb64141d66b98bb39fb641c3d7ab98604828241b5a0bad06b1958e42e5e0a6f06738378c1dd60deb0bf5820cc12661f330bb98242c1c6608ab0739822248e720d833aec8202412620c490baf8cffc1c865538a39cc28241b5a0bad229c87d7ca962477139b483b4412620c49053c8cffc12d25539840e8317419d945398400838b48272613905c0833041a820d18b09cc2ec4ec7141398400829e41cd217b105c09d8e619224f68ab1cc2b9cfdb166398400826041b020b3714a08295c1dd60deb0419824cc121608ab33ec5b0e61a6208090fad8236c19b675d9070d8346c1e361f9b0b9d85eec144e093b043d85d1c158e0e5b0fbd82e1c813167d98504836b4175a337d19818360c163a0ced062e82074ebb2080904988312467fd75d98fad8236c19b60edb070d8346c1e360a9b051385c9c170e0c27228c5fb662f4a0dad06b19c7a4fc3208090fad8236c19b60edb070d8346c1e360a9b0fcd85cec2f760a27041d824ec1576087b0ba382b1c2e4e0e5b0fbd82e1c184e451906c190264bcb2176d0fb68220c19060a830771836bc2f7e73e9075f930441462595904198242c3f721fa9043483b3c178a0c1511d782c4416b229a0acacc200418121fd3043982e0411120d5505d890882bcb3699906048358cdb3278993bcc8de54148a0e450bd782dbc3ede441105189916410661fd30b958f4b4da9230611c6a591662f4a090b072587ee45daa1fa904348206414c2094f148682f1416222bf706e75de6610020dad0775837ac106609330bb98392c1c6608ab36a483854122a7ba106ea5b66610020dad06b182aa41b520bf706fb9aea43f7169998400836b41ac66e99055482fdc1bee6ba9053c5ba66f132080106d68358c95320e15048a85ebcf7422f8aa54cc30241ac64299052290c6285330d6306f183bac1bd60833049985dcc1c6608ab36a45e2661ac6092f0697832bc115e66111c598378a81330c010bd282d8c3ffa09c50fa18230c182a20a70409832b441de44a105be832642f023ef6a18cc21e412160d0b0419828cc3fa6172b0fb99b5228a330bad05b19a30414c6081d34548ac84db223b8304095f86614120bad0768824c41a620a4906248cffc103a0c5d04b78358c16c673e906f183bac1bd60833049985dcc12160e330455900648fd20d8311d09a3041e3620a705f18ff5a80330dad06fb834bc195e08af3308833b4152a3872a3f4c20041b5a0a79055493ea4da9173e986d68358c3ffe0f03064182a0c1b5e0ebf2608821e416160f0b049987ccc165617cb12475c7a614120dad05d68358c16c654b123b89cda41da209310698829241892084919ff94544103a08a334608398c596e0d83056e82f8cc4a26e11070d87cc418b60987062882ab411220a2d04b793da4fed308830541927041b5d4f6986048358c1bc609eb0bf5828cc3e66097307398aa2ae6d317a505b1820243eb608db066d83b6c1c360d1b078d82a6c14361f9b0683820ec2e4e0e5b05c38309c58ba0c153334820b41026599106b891282ccd30c0105b182ab4414e0b5327909124464766e10b134c202411b60cdb068d83c6c10760b87162e82d22c8d30a090bd282d8c108e0c4733c88386c1a361f5b05bd8261c150e2147040453ea610020dad070a824542f5e7ba120c08327ad7533ddd06f152ea6146e0a5719818f774528143a9af548211c188e0a4707238386c1a360f1b054d87d6c16f60f0704c382a1c17b60c9b04048cd1c3fe15ea98bd29eca43eb608db066d82b6c1db62a47070d8346c1e36089b054d8321c144e083b077d87dec170e0a0706139a2a4182a478904989fca2d1530a090bd282d8c1a921fc5150a82ab2fe530a0905b18292418920aad10538394cdf223ea6bd94c2824175a08090ff8824c414920c4919ff82074197a5929070d82bec3ff617c70fca8827c1cc55929860082d8c143609db064389d1c1c8209a106d0918a4155a08ad06a98394c50bd462986c382e1c1a360f1b077d8301c87215229995b91682c4530c010604828242f4a0bad0fff82dfc3efe0817041b83a3c19de099f067f8de541dd609eb06f585fac10660a33049987ccc2ee6090b04b9838cc11560e73044499624155e61490768824c414920c4904249d524182a6d49066f97524a5921ff10fad8236c1db63f1f070d8346c1536379f050d85c9c184e4f2107208207418420c5d346094a04ee9152c984008300416c61f31159f95d2418b60e5b070d83c6c143609db04e38d604790e0e4113a38254c18420ea305c09a3041cd2774986c1829e2ae930c0105b187ffc18a208910550827241c82218707168254ccaa20bbeaea4cc2fc1801) (ReplayFast.packedGroup 6 0xc1d10c0826b41e3617cd06038291c103a396d064a9e6d414ce1f3905fc8308ce06a0c96bcdadb4d41c860f0b067a87ccc2f9551b586d688fd475460d233352833b41a160969051987dcc50f946b58bb9837cc12160c4b06e5825ac2ed632ed064b942d41e3622871dd08d4b42f9a0b990fcc829a410d2097d06ca8350c19e950b58bd2836b4180e0a470fe395a94a34a0b350bc28215414ce6d35143e825a419da0d231d5183a2c16660bab067e87d72da6b0dad05f48206419da0e43053c514d6181217a506b194754148a0d6706ab87fdc3f5e09ef0bf7836c4a06a1fa1043082d84f98a08f1053787f4c18660e330419828cc1266090b0bb58322c14e632ed336282fe4183e0dcf069182ce4974270358bc29b992a06b08010bd2836b48daa3a2d057482fa41bd20dcf067682ce499aa0b810fe9820cc13661773043585dac13e20d191976820c4123a0c1f04978340c2f0a1fb5043a89d4ca5ca0a6ea8ead535410020c0906d882224401a08730419826cc2ee642d4a36ac20042e560aab041987ccc136617730b9990b5613e209190fe89b3561bd20b80a66ac7f44407630e4aa6ac21841cc22520a26ac358c13c60c17051b8b39452aa3350a86ac2e942f4a0dad06b192094a32a0dbd0bde8278c182e0e17049b82e3c3f3e0aff0fd68238c19c60db1352a87e8416c27cc5056f87f4c18660d330419828cc166609b304358322c1c160ef11672820c415a60eaf0f9c827fc2f0a66c51dba9b994185d6a55840082e942f4a0df11006826cc1b660bb30bd9820cc1466093305998302c11160ecb077582f2c1ad60a6b067982d2c59ca2221048c8346415a60a650fda82ba41bd209ff1dba830bc92ca0b81075787ce41a861fd1076085e1417f208f5067a8baac2f9a17d504d682b7ca5ca3f52a8cada254f12a649526629739410c20e613e6287f4c18660e330699820cc146609330599826cc17160eab04358322c10560deb3a4ac382ca92b0db132d2592561ace0d572ff25e2561bc20aa72ff25a25610020c0905d285e94ffca08610730836c4aa2a17e10ff083c246a5a0b39063382ba4144a08d90ff98202c14660933050582a2c4bba66c5043487ce2aa2b0c090bd28358cf98a1fd30619838cc1a6617330419828cc12660b330f99826cc17160eab04358322c10560deb070582aac1de20bd1041893054148a66c5059c8373a982b1f391bca918944a41641585d28358c4a420cc5057282c941bc63a4d04be85d6414057fe598fa97392bfcb0c090bd2836b49eca1fa12072973942f4e1f67050b82c5c1c12090906d8837c413660bb30bd987ecc10660933059987ccc10e6172b0775829ac19e60aeb1bca824641a32712505f48325c19da0969048e8299c1a0617850fda92b96a5ca0875246254b961802294d2172c7d8415c20e40ae72c20041b5a0db106f8826cc2f660833059987f4c2e560cf3048c837a417d230b4a072c200418120dad2db28358a9ecb08010604836b41ac64da53b3296d96188a0a450733836c41be209b30bd9820cc16661fd3044585cac19e60bf913ed8348c1bd230b4b4b2c86547e6949658400820c417e232fd04d9839a450215e658bf4833b2dccb09d5063a89d4aeccb08010bd2836b41b620df104d982ecc2f661fb30419824cc16661f330fe985cac1dd60a6b067982bac12320d1906f482fa415d20ced1872825a4123a0a6905c08219c2f4e1f67050b82c5c14ce0c6707628de5465da0d03064b87ed42f0a3edd12d98eab461c54da584308398416c271a4b2d2c3bc46f2a0bd10418894843e724624b8d2c2b9cf94951a585d695a94790e0963059a85cd417ba1f9d040e55a964f6a0bacb352c2e941b5a0d6306918248c19da0de304b48390c118a0a78be52c2004181217a506b182e043fa60c330719834cc2e6608330519824cc16661f3304d982e2c1d56086b0645820ac14e60deb070582aac924a0c45052287fdc3f5e09ef0bf7829bc545a228706d883c6c1de20bf904188270c125e17851e43524961b627e24b892c36b43f4608630fe18cf92fc4b0c09077882f4410621f391bca822248c4b0ba506d68358c7d9a0e2505f48206417f20ae506768248c1bc60e1306898f9041406089d065a822d412ea0df4a412c2004181217a506d68354416a217510fa8823441d4e0b970bab828dc7e4609b306d985ecc10660a3305998222c3f96172b05e5833ccb58a1fa105b08235c18ea66c5042b82ce47ea60ead04d6828b42f9a0bf50fba85dd41a460d1d067659b16174a0a25057489f6ab58b0dad197e8246417d20ced3162c2c741e3a08f4be62c200410c20e6105c05331610020aab113a87ccc10c20e6117ba56316103a174304095231618120a6f046b8339c111140c5875f83a342f7d5f45bba2825dc1b1a173ebba2c2a343f1a0d76b3a2c7cf417fd47458f9e8257af68b0a090bd28902c7ec20f1b058d8356c19b60bc7040487fc4bf0a0c01050482d8c736e7a4507388907414e217c90b9883ab413820d87068d825ec8c8a0be305499a3041d45464596f982092f48b0a0905b18362413b60ddb070d8346c130e0a870756828341ca608acba22d27e4cf0a1fb51fb083c6c16360cdb040487fc49f0a0a090bd28daccbf0b0c1512768e8f29f0b0a0905e495e16f60a0d88b3c2c2cfc8f0b0ba5056990612b70b36e105355ae1610020dad06b183854122a17af05cf8387c1baa3ecb07258352c16960833049982ccc1dd60a6b067588572a30b7379060a5861618b20c14a0c2d8014127e6e84af42c350417016e859bf68243c174a0939314259a161ac608630fd18f28c3f064a8585e18fd22e50b0e21049087fe2c50b080106d68358c12de5b0524f889fdc1c2a091505cf8387c1e3e0c9f06ea89fb41c960b4b0681820cc16660eeb06758218c3f460a131e6e51c164c763e3abd82cfacc13b55b0584008300414120dad33028386c3eb608090ff883b441ce20d7106c482f6c1e360b1b072082cc4dc0a0e15058a8387c1e3e0d2f05c68e63adc0b6ad11b2d85cbc15be))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x465dbbce836b4c73a51ed067652976faf27444b92edf5e48f09525d8bd2834b41d4a1f230ba957176e8ba09a6b62ec5e943f0a662cba2edf5e493f1545d873e829a45bb9445d878d82c6cae39585da9728cf34ef9a2180b82ec3004124e289d078d82b843ec23388b7cec5dcc561608f2bbcec36b4d73a0d031d64829ac1e3a2dc8b5cec36b41c3a091d1084820d2c73b0dad36ce8397412ba3860b6cec36b412063ecb053587f541266175d1370566761b5a0d6304ae823f414ba09190bb9833cc10660b330775833ac1bc60a1305d151a761a06090327f6825f410a63decb94ec30241b5a0d63378e83c241a2e449d06818240c9fda097d15e5512761b5a086b0535820cc12660ccb0b95823cc19da091904ae99db2de3b561d049f9ac72ee3b6bed067b55c7641ba0c00b38ec200412320d1906f48bf52d63b631d258ec36b410d64bed1df058c7612060cfd2e8e5f4762f1a0b6eae8ec20041b5a0ced0b9587cac11560aab0419828cc12661f330bb982b2c11961733048c834643e6a0c692af682e02ac3b080106048358c2ea21f51058482cdc903a172b0f95822ac10660a330499821ac19160deb06818240c12fa29410bc9942b2903b0dad067693fb410d608330fa58332c3e6a53d0a7f6c36b41ac60d030481825f412ba08fd1aaa5afb62f1a0ebea5f6c200410d60a6b0419824cc3fa608f3048c834642fd22fd4aaf6c2004164208a104da5e7b61cfa0a6912705a7b61a060903073e8c082a3db08010b9582aac10661f330bb98392c2e6656ed848c87f54484e2474bd76c36b460420ced0481827a4b70952eda8b683622c5db0e6304b182eb416c61f23045196312e9db081d0b918204ac9db086b0535820cc1266172b04799b522e1db0c0905d285cac11560833049982e2c14e63351198c55db618ea091eb3b6c2004181217e1040882ed2d6db0ba5049c82d841206272b24b650db6174a1f6519a88a55412054d6d8b998fe42eadb08bd070f555b611ea0bf1166e82f2af2db0efd1caf8240c92db0a6b293696ab2a2db2f5d05b1585b6174a17730479833cc1066093305998302c11161f8b0bd9942b415ca0cf1075c87ce2a4db20e529d6589b610e60a730419824cc2ee60e33045596eb2a8db2873140a591b6141217a505ed82eec1b120aa505c8820e2a0db2157182b581b62f8e0c27070d82a6c143609db076d8809aaf5b1fbf06bf83bdcf75b54b11e0056eb61b5a7cc525d6c2464781653ad84008246461ca6cd4bed6c2eb416c667912a588855c10261ff10fa187d6c11b60edb070d8346c153617bb043d8309c1972096334608d7b41af156adba5682022cd5b17a50467834e42f9d5aad86d6821ac14d60833049987f4c2e5608f31e96833b417d20918ba56c8c5c141154ad8bd287c94f1f20c150ff88cb843ef548ad855483aa41c3150ad85d28249417f140ad852182e8afe5b0e1b0be357cb6141231e51dd082cb4105a0d88b396c5e9417fa0ea51ede85d4c1c360ca70fad8346c10121ff1048d8376c4e8d4d2d86d685ee4163a0878b296de4b41749452d874c83362f25b17652416564b6174a0af105b2827c2e25b09b305d985ecc10660933059985cac14d60b4b1d37558b6bf9a662d85048e0b4679a57cd040487fc41e360bdb05c38ee841d5a0a490be483622985b0d630bb1825f44bda0a02a216c7d5411aa081d0bca83902905b0ba50672900b46f29602d845485e92805b0eeb1ec48fc8abf9b0c01047083b841c8177cd878d95f36148e1fc728d251f3614d20e7d044e56f3610020c0905d285e941b5a50d506728319412ca09290714913548d1a0d5105a885d443ea208d1075382e5c2eae0e370b9b916343f420b61046b831d4b29a44cd078d82e1c450e0ead059c828b410ae66c506458262c14661f330f95830ac19da0d2305fa513361b5a0c07052387f1cd69a0ced05f4827e41116098b041987ccc2ed60c2b19768df6c196e08552da6d5a9416696b4d8bd285cac3e56083305198242c2ed60c8b197689f6c196e081928d28e3f42f0a0a56aca6c2eb4183a4c4d10c0921341e36172b0f958301c148e1fc70419828cc103a0dcb0bb58322c72da32ed05fc83254196e09c3047a95a941b060c62a626c5e941672392d042b829a415d266c512f08a1f2909b0dad05d6886041e360c07052387f1c103a396d064a9ce3413f2088b041985dcc1b96668d143e5ce362f4a0ae9042b8fd4c135a17cd3cda8be2414ae0cb70bc2946928b1b0dad1896827c417d209b306d985ecc10660a33059985cac17960cf3067698b141a31668d858e823d28d1b0801060485e941b5a453506f082f842fc21fe1078482a9c2f4e1f67050b82c5c14020db12fba8c7d4cbea460d04f8826cc1b660bb30bd987ecc10660a33049982ccc3e660c0b044583b2c1dd60bcb0535833cc16960aeb28da8346465da0ae905f48325c18ce0ced04b4824741e3a0b1d053387ce41a0608f50bc282fe43f6a2eab3bfa94b942faa0ce6a306c5e941b5a0d6304188afd414ce0ae905f48319c19da7bf504198302c11160eeb0f9c82fe418460923064b8378c2f0a0a7d3bfa93fd43f6a39c9054a8eb229feb52e52bfa5dfd6dcca57f5867382a5410ea3ac8bdfac5e941b5a177304358f3241a320c97048e85e141a061fb5043a8339ca5ca6e64b2fac5e941ac6172b0f95822ac195608330519824cc166609b306b985dcc1be6086b0bb58322c14e60deb0705827c412320d191976820c415d20c97053387ce418ce178505fc8248c1bc60c133fba87da410ce3e41076287ed495ca25b2bfbac25f43f315f758bd287e8416c208f106738e724b0ea172b0f95832ac10660a33059985dcc12160c4b06e585dac3fe60c8b04158382c65da0c972b3a8236413f2287d063387ce412d20db9059c8fd4c135a17cd1b91559d62f4a0ae9040c8319c16723f5310c09b9941d5a0f1b0bc2828b4180e0a47053395a9471fa0b35067c821543fe958758bd2836b4175a46b504198302c11160eeb28da82ba417d20c67067682ce47ea6) (ReplayFast.packedGroup 6 0x7e5d0b9989cac3e660cfd111a5fe8e1b5a0dfd1a508ee6cecba2ded1bca59e8eae3a2026a3d1cb02c2ffd7ba386d69068c6f2a0eeb06f5820cc12660e4b0719822ac10ea1fd53b2e8acaaab47635d2cd182dec5902571cacd1d8d7416f61f7b3dae823eaa347087527918c16a83470875232e5fa8e1002176b06759aa8c10660b3305c085cac19e60b4b21215aa8e1b5a176b0675820cc1666172b06799170c19d96ca3a251836b42e6639f1191a5928e10ea3ccaa251c36b43fa61733041987ccc10d6176b055587e8c10c637bd050e8eec29e470dad0bd68295491ba1fd4a391c36c413f17b2384009c20cba460b8104d8835542fea1fcb3211820aaba471fd1074a823d4aada264906e55948e18023b3305045e48ee3866822ac91d508c16c2175f0faf9f3141cc208610fe9830cc1c660d330b99820cc14660933059987ccc13660b8b0755821ac1916082b0539837ac1c160aab19a895252a84749c32ae15908e10660a3304d9831ccbef96823860482e941b5a2011153a824cc14e61f8b05358cd441be20bf105589457411121fd30b9985e2410661f33057285dcc15560919068c827a43eb22002aae1de70caa061f5ea2e1c5fa4123179c385d29de0cb206173ea4e1db90c16bd71c385d29110c12ca092938768d6d2bd876b3d078d85e6c1cb60bdb05c3826b41d5a0d6f060082824175a33cd14a68c1541c820949052883a841c6a0b3523a183a74108e38550fca5a30ec1860ba4a461c21cc176608f33fbe5830e19ca37950775837ac1066093304d985dcc1c66523ca3a1c3334b6997b43875e828d2b6870c0105d687ff41c4e36e3382e58d0e3fa22b4938a19950aba8709b30bd9820cc16661fd339c15950e1b5a0863042185e0c19da318315245c50e2e5608ab0419824cc13660a7311245b90ecc86379507759a90c1bd56643a0218cd4410e60a733521c20cc126617730725822ac8487080106d68c3941a320919067683b042eba17d4a221c200418122a7506f882fc415620cc104e89fcf280870801043a9c4b4695629bd041a5de0ea7060e2904948cd444a42087304198392cf1057383867996eb2a7070801374193a0c13660db30bd9820cc14660b330fe985cac16e60cf305a582e041a32091936a4822843ed20a950bea5ba0e95064e839106837c2ed070801060485c8411620919044488d542ee54a838400836b4136617b3041982ccc3fa6172b067982e041a320919053497992f10708751e035620e10021f99046085e62e1071fd30719820cc126609b3053997df2de070801060482e9419ca37950775837ac2fd60833049987ccc13660e33073982fc48a060df0b681c282416c60d4d107e5540eb9ca626d19a85140e3fa20bd119b85640e10ea0c551a5587f52e207515d06f85440e3e5e0a43334285dac3ed60ceb0419828cc16661fd3077985fcc3f96172b068582f2c19e60801114383c6c19b66f7d056b987f416320c232cfe85f3c7ea609ad075685f34145a77fd05c0839a4146224810ba0833d2effb1fb10baa87fd2cffb17a5059c85ce42f9e0d6306fe8233c14064c2d073e957f41066176b389292a143f4555fd85d28358c1dd633e114d7567f6174a0a2505748dc04156a0cd8b0fec2e942e8a08691240930f450f94efdb7be938f2edfb17a505c2820243fe20b310698913e41c360afb0ffd8261cd9fa0f1b058d91be2d9fb0bdb04939c4f478024cbcb27ec36b43fa61733041987ccc2ee60aab068c8246412d23c0abfbeccd44a4795f7d99a89a592defb17a50bf28f004502a1ff11f598289af6fb6cbd0fef56df616b23aed215e82a3492fa1fdeb1bec20041b5a0ee904f482e0419da1741042191f32cafb0801057483864490e0b411220525f618020a090bd2961f417ca7e7daa58909f41ae20e7107208ee741b1209db06ed8386c1a361f5b05ad82fec95f20808a13ec2d8c3fe231e50fad8336c1a5a0e1b078d8204c13b65f2cac3ec5e94ac7a0b853fde5c1f618020bad0b9a910b416697fbd856b87cbcc6f20ae920568208c1bfa09030435829ac106609331d0189772a77b0dad0fe985ccc10661f330bb9821ac1556354d068c596f617161f8b0419824cc3fa60bb30479948f2a37b545d20de586f616722752a0ded7af410c26abcaf5ec36b4a8ba6abd3e62839842e66290d0f99827a444696abda58e8ed02957b1fb3291e5caf6572a37953cf69ebb2857b08630bc18210c43ed6cbd854691c12997b0a09075685f246cd964bd8b9583bac6c1578bd85de8e532b17b0d631822836b412060d03047e89cd2817b1f85391e5fcf6759a0888af9ec5cac11560aab0419824cc3e6609b3053985ccc9ab96b3d860395f32967b0a0919e695f341e360bdb3e9ec2e1c1d5a6d3d869682cb4a5d9753d8bd282d8c1ba60ed304095e4f64b7a593d8fef83a342fbd493d9a8e836cae27b17a505c295ab2c27b0f1f06d89c3e2fc7b0873151e820cc7fb94e3d863a951b487f1563dba2e9c972cc7b0b61045e8ab244d995a3da17283002d47b516d1fb0528f63e52723d94a6958b2a47b7cc5361e82462847b17a50fc296eb41b4d6c3db2ee83462987b0801049097a14da69643d8400836b410320b4104b4821a417020ced058c828841c4237010ffc827e41c5e0d2304dc836e47ea60a7504d6836fc2f9a1f74a9eec20042f4a652d32ee83bdc2f0a0bb73aeec39a4d9a955dd863a96172cbbb080106f882fc42e420cc105c052776100248ad06d65477663c209b2b0eec28242f4a0bad05b18286c12360b1b064d8386c1a360f1b054d82dec1b760a8704638329c17b61f3b04938391c1026081d0752949742e4617532cae8d42c1b1148dd86d68392c1a960b4b0419824cc1666172b0535833ac19da3971048151d7678aa3c00bdaec386c1e36089b050d8336c12b62e1cb1aec28242f4a0b6304a28351418294d5d86f882fc410020c0906e885f4466e1595d850485e9419120bc528c25457610020c0904d88bec2fcbb6e5d1e969d972dcbb395f053e8daaaecbb0801041a898ac3fa9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b1389e8b8ec1da25778b525c2e943f425fcd053782614a095424b85d28383c14ee0bdf2a589c4f42e5e175f06829edf2f0970be904fc837e41a460870b825d02f42f49504b86d6947b4d516779d3f51833b4d1161fa2bbc5c7f4c1c6617331b55820cc12661f330435837ac155658bcb1c5c28241436366d10148386c2f9258b0bac5c3004175a1ffd078a822541dda0ded3da18247ae3170eeb06f5820cc1266177307199542add1717ab0435835f41a05568bb6518ed74ca167e3d3fbe56a2ee50a0800b545c7f4c2e6608330f998392c10d60aab1d375722e3fa60e330b9989cac106609330f99821ac7955588bb25e8240ad1170dad052e82d74b70a0902b045c7dec170e3ba10756828242f4a0b63351e8fd8416a6275cbd85c5dac19d60aeb041982ccc3e661fd3067992af2fa1708730539820cc126617732a85c22ac86e5650b84d987ecc77fa08330f9982bac10c635fd1bbe5842e18120dad05f8837c417a208b10444821cc1066176b1e6487e8c19da0a5d1aa85c82e1a260ae4a905c230c3e8674eca105db64c1a1e5c0b856b824fc163e73f2ba05c28242f4a09e1071a8aa543ff6080706038281c17ca1739070d8346c1e36089b04ed82e6c1cb60b871dd082b6c1d5a080905248c152e7e717a532598241417ca0b5f063a951ccece6096f3cf9557ce1b9e3b552da98240af3e77d7305d2824e483e671f384f0839daa3e7172b047990dca83e717a511438a68c1e360b1b1e399f04c1cee0b850f978d9f4f9e640f30fef99a144e1651030bef5f3ce130e17871fa98386c113617cf04ad82ba412a20e51143e821a4119e316114369948a81e70ba506b182d8c1d5a0a2d06968204c18260de319c1953e4124a17c306298218c53c2081aa1b9d2eb41b597d7385d287dc412725173114383c6c16360c070523925ccbce60b3ea4b9d5a94e0fa6752a8b9c7e84b47a25bd2a8187f7abce76ca338599f04cb759767386b18278c174a17a5049c8b39414d64d13049987ddc11d61f8505c2827fc1d5e08630521832faa8e70ba50569829941aca08e50672828fc2f4a43b3060f87e142f6e67b30fd0968f4b9ca25bd0fb759ece450e0f1b058d8301c148e56a5383e82dbca1aa1f6ea1d9cde541dd609eb06f582fac10660a33049982ccc1366177304858372c3fe60c8b07198272c115609f334619eacc3f4209e1048c94f741a317ab38bd28d1cc2f4a6f5305c282ebc996642b3848c834641bd20be92940532cec87a0e19261e836fac9670ba51246824e4e1a67733279982d7ae167172b0455820cc126609b30bb9829ccfef94f33863a94b92ee670ba530998234c19a6096f06b1828fc1bc60eeb04f5837ac10660a33049985dcc3fe60e3304559c4ccd1860b5f063a95774e47a250cb899cb2d41bfa657cb099c5e941ac668d3059c85ce4f46609e3056f8b3949a264392bd19df74c3f6a096f0be7837f416be0dad06b192cf4872608cf0fef97b0cf2465b5304a09f31410c20a030fe9830cc1c66173304be839f410660a33049987ccc1be60b8b060d829cc1bd60aab19a88378c19da641505118c0dafba70c0906b19a74c108a0c450722829bc1b9e094f28de90e4ad3a74ad3336985f3c1bfa34a104819fb4e10d60a6b0419824cc2e5608f3165a59b4eb5a64393149a85f3ab5a70bcf149a829da95a71f7121c982f3c3e9e3c3506fe8d284e57a69ed0435829ac106609330bf9823cccaf968d3aaee82d7a91a779ed258e5c34e16be0c753da982784b47a25bd2ba95bd4e174a0ad3346183bdaaea70e7733a9c7f7cb79a17debda9c25bcbaa55b538435829ac106609330fe985cac11e67d53be628b2d2baa70ba5100a82cfc147e6ca334a99654cc72617ceaca9cdc0c1ced695385d285e941ac61f713a2e82ce42e7217cf0467837f42fbe4c2d28298218c2ed61f6b0475833ac75da08330519824cc166617f30b9583bac13560a6b06798b2d4c6fa0de305018a1f4164a4212a829c2824985a08432a7c9dbf43eb60cdb15a08386c1e360a2d04ed957f41066086b33fe9b4f43fbd6393b0de85e9287270c75391e839dabb27518104fa5b64e127e4f12a6c9c2e941d9a4c930742833da8b270ba50bd28f0042fa60a2704938349c17fe0e1b078d82a6c1b0a0a850fad82c6c3fb60cf706d79d98ce2796a9385d282894f125729385d28319466a20bf91ec6831cab9270df128ee82fe299270ecd06a6833dc2f7e7b23075f5e24e15d2358cac49c28242f4a0e5b05ed87decc8da0d8905c882a94c30a0c50a789c2e941b5a0d632d0982ef42f7a0c17051b824e4da263d2d0fe9820cc10d6087507015b44e491a7912a689c21ac14d60833049987f4c918579138400821d41c06086b0535820cc12661fd304798352cadd96e1385d29984c4022086519ba5984e174a0c691a709620ab4271fff35f18205c106e0cef13f09604a8427080322965f04e2ee60cf3041982ccc19d608630fd18208c2f86377cac09c923484c568138bd287ffc2f0a0aaf3136993f466a25f3d2dd6833cc166617b326ae59f8e141217a50594834a41b116be38bd2822a4ebc61fb5057382b5c12de0ba51246824e4f4c575e385d283b5c15ce0b1f069f82b5c1a1e0d6f071f820fc12de0ee7327182414adc60b3f05699198aadc7080105d285e943f0a1785073b87cbc16c209393136993f4dc86335105c097cf41d6231d52dd65938e174a17a5049c9c38c16727e630be75c38e8ec61fa133b193d8cae3a0ecd12de9058a9ec70ba5073b83a1494c56763adb182e928ec70ba539b196d8e167e0ad304c29f18ae6c70ba50bd285f4cdac60e7707429458adac70a090fb883b34faf2204b140a8f604f68a0f1b05e482c6caf095163873b82d8494c54163ac8187f7afcc75263043a8d2ac5b967fa2bb31c2e94ae3a098505275198e12727c62bd31de18c94c55a638bd287e142fe14a6385d2824e4f74552639e96821d45f814263a2319ee8af8c764a328d15718e175a0d2d0f91838341cc60add111d5118e10ea78639a55836b47a5a) (ReplayFast.packedGroup 6 0x919073b85e3466a2689abdbdc36b416da0adf0fbb932ac2f1a0cbeb1bdc2004174a0dad0fb89a9ec16da0def345d821ac14d60833049982c143fa608f3068c82464ce3a0ae906f48f434159e571d061782e04faf2785b073483abad4f70d1f060095c743fe208090f98835c41da20e7507209718c12820b3104e0892341ade0ba50bd2932acfdb6274730dd8234c19a60a6506b28276c2fb60e1b044d8316c19760b7b045d926ec9b7617390be2885b4182a396f0628536ee18120d632cdd82914129e388d1d16566ee1ac6718b06f1526ee1b5a0d6307819fda2c3770b632a588204afd770c132f5dde5b41bc56ebb8f9e82614ed7743eb265555aee2f4a17d3382551aee2f4a08a912de968f2d577083106d8964b2e5774a3d0bd254aee4b7a5ddb2d1e83c6c180e0a472b529c1f2e977641b2655552ee2e7a7ddab25dd52c4cf22606d3176562ee459668bb86d69e2f41ac570bba22e8249aa1776d93271d87e84174a4f3b04c282cfa9e77096f071f82b5c174a2015059f82e341e1e09770bd295c7416360f1b269d82e1410ea6f5aa69dc21d4b916459b331d8f434a5b66f5b0be78cccc7a0208cea89dd93f4856664ed0bb9820cc10ea588aa71dd18ec149e0b8d0787598eeef1655daa31dc2e942f4a248d281d9d0ec1c6e09ef047b837fc170a0ad305c694b6c135d743b85d29076c15a60cb7060f821d4b91637951e969c62aa077403b043a97f6a80770dff3fedc2e34157d5fdb85d285e9483b60ad3065b83bdc183e4a5d1bca9722c167217391e96838bc572a09cebeedc21349e255ddb85ed82e1c124e6d02baedc2e34137d55db9e969ee6acbb7083d0f9e8318c2ffd59db8fff822fad3b70ba50fa28374419e2493d043c5076e15ae7edbbccd825bc127e76daa76dd9b6c2f4976db85af828fcf5b566db8be990aac93e17adbb1cd9f56c13460b8d2c6d825daa5b708751a559722c7a5a64ed06818240cb116505b2cce820cca6b60bd4ac6dc21d481b65c8b1e969ee6c8b3666aca06dc5e9494ba0b8537adcd2acb9163d2d0f97993b4b116505b0481820cc17aa0cfd29adc5dcc1caa5281068c5f56e10ea5d5bae458f4b48b367b9b1e8682cfc1cee17a50fc2836b494ba7d79046785f3ce8b60d0304819622c3efa08332c4985dcc1e360d19048382c1c3f8e091d37458304c16c65411073a952c4b8c60812ba2dc21ac14d608330499947caf0b717a50762941b4a95a1f233ed65416e10020dad06818240cb1160e1d067e820cca4360c4b3c8d83462f7370dad06b19234cf3da469d394e54e6ef4360dacb1cdc5e942fca17d33acd95eb415ea41f0bacdc26341cee42ab0fef5166efda635d0bccdd506c93360b6105af5266ea3367d1d05375466efd365e9ab0cdcedd42e72441abf4dc21d416bd5e9b85af836b42f1a649b226a9aa6c66a2436d250d821cad53753bd19a8836b410e60a731d66820cc12661773045582464b2360cecb24dc28fcdf3a0d19048c9a26e10020ba506d68358c823653bd35b69646c19da172b0455820cc126609b305c58312c1c96086b06f58340c8a360bd5045082e0419820efd06788378c15f2720aa28dc2004f2370ec105ca5646e10020dad048e83c741ad22475331e5046e10020dad04ae85d742fd2272b1f6582f541d820b80bd0dc7f4c4e5628cd250dc20cc12ba2b64a90dc36b42ee608f30419824cc2e560a6b1672833b2a8376bed04ef5906e87d6701aa20ddb84c159d781b840085e942f0a75dd07575c06e2f4a2917063a85e94167e704b073b9cfac17ca2287078d82c6c180e0a472b529c1f4b27973eba59e964f2a7d70bd707468275a87d709a313f0828fc127e17a53f7585f94102a3c0105138249c1c360f1b0fad82c6cea964eeb073b5fbaebcd60c753b7593bae3f1a17debb75c5e94e5d60b1b12de83c6cbe8a228705f2972aae5d70c01050485e941b5a0bad05b185f7c12de0e773dbe89c2ccad652ab2dbe82f94170a17cf11438a68ca9f21f2f1fa983c6c9b560ba304d683ab413f60a47041182cb41a5a0ced040983074105a081d06c48e5b413b61f9505e08a662cad717a50ffd8301c140e0e1b078d8226c13b62287056d82f94404d5e6b8fda828242fbe096f0fc698bc41cee25bd213587fec180e0e1b078d8276cfa79426b860085e941b5a0bad295582f941bca0b8511438a68c3e5e54f9078d827ec120e0b070523839d4e0fa5eab26d5833b4183a081d1cb68337415ba1f9505e0838342f0209510596834b418b60e1b1ad6536ae1ac60b630b95822ac106609330bb985dac1bd67cf305d183ab42f860d2d1d2357aae175a0c5d067e82fa41046081d205683a742ed60e3504198215496f152ab86009f9f4141142ab8bd285f94f7595cab858d91d74c7154cab8bd29082c3ea609e50bf282054780217d304e98289c124e0d27070d83c6c15360c5b0fad87fec1a8e0b1b0fed9ff2c3f6a732b36c99d62ae6570ad713f082824174a5e2b0ffb82e3c109e0a4f36c98383cb68609f72ba5825441ca209853da58a0543fe208491239578aed8565a2b23159b64cb47a4a2b05ef518aedb265a3d04ef568aedb265a3d056f528ae174a6d932d1e95c7414de0a7704c2979cad857093f059f9bdf412de0e7705d28361490564d131672520ae174a0d85144e825bc6e0617cebfe5c2e941b5a0d6334e583c0c11060ee3059b8213c14be0bff06d185dac1066087336c99164c13be5a3d3aa5831d4513a0cf705178cd4414727b0ab4e5c2b5c1b5a0d632a6582ef42f7a09e305c787e7c13fe0c030435829ac106609330fe9821cc176608f305d29b64c15be5a3d3aa587ddc1b0a09393fbe5532e4fc2594b34659b64caeda758ab465c2e94b6960a4f36c98383c18ea5b4304fb8ebb4130a42bd078755d2e174a09e104c29ed2e6e0609b6ada5df52cb47a4f1305ef95c7414ee328b2b455f52eaa961f7136c99092cea970c75277e5552e1cee0b3f05d283614ad15594b85d287fdc3f5e0c1f3b259b64c2f6e0a6f06c2831d4b68655f2bb25da92c1012))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f5705af5c35e19e20cb1075882224a50250c6afabc2e942f4a0e8526ab822a42f4a4b673a5d82cfc766a17d30455824cc14e63351295d85f7cd82e1fdea6abc7e84c05a455728ab932aa8aaf3b352d1e91aecf27a1fdf332b85f7aa2af793d2d1e5855ec05a0b5f38f992d9c167e56bb073b5d95e174a0ad3252b5995ee2860bd1199a5e95e3e7a0b3ead2bc2f7c68224f12a52bc2e943ea60a6506b285d946f2a0eeb04f5837ac10660a33049985dcc12160a2b0645838cc11560b3f071f9015e1a7e3b352dd69ba5c100217a506d687ffcc05a4cab0526839348b2e1f850bc282edce3164c3d070c82d0412d20b8106768348cb5154597accb9ee04832d5997860082eb41e2a089504209d99c18ed419785af9325cd8ba0e76b74bcf4b486e54e97bd3395042ed2f1f713a4355a5e18020a09061a8258c2f8e0c27070d82a6c14360edb2fe68334415a25a62b64bdfcb414354c97877385e9416c61fff3f8b85f4c1ba60ed305778204c124e0f1b058d968f2fe2f391706b7831d42f4a08a9297255c5e18120ba50bd287ffc2f0a0aaf38c595f9cc4da42b319a8833cc978e0b3306d885ecc19e2711706e88c26af22f753d359e5645e3ffe0cdf37539185ae22f17a506b187ffc2f0a0aaf215992f1c61020de30491985b2cc2f335137735185e3ffe0cdf2333833fad42f17a50fc29caeae42f6be704878347c842f0b1f06879705ea82e68d2b60bd4d1c76694c1785d69482c16c5541784ea821d415ce4fe7200b9e99c4b7a5fe72b8e820f4c9754017845e9504499555fe7b04591174dac54fe7b943822f4995557e785c587e2c106609330fe9947cad7cf46e7068782e9493ce095f06278325c1abe09ff05ff824e4edce0bdf1a08942ec9956178d06df5279ebdce0d1f233382d7ac3cf080107409199c19cd5ee7858f9db9addcf0d8d388182fc2edcf0c752d1e8c424c11546e7860082eb485ce0a41060787e0413da0bed34b350b9e121e60e724738347c174a0b3f05699199c19ce27e11bf68d044cccd48e7850a8247c8cce0d5eb073c2754e6ce0b1f27b357d9e174a0ad325b353d9e174a0b3f05699ed9c3e7a5c5cbdb3d2d9c10ee4745252e52d9edd760ba4b9b3c7dc4167e0ba5056982b9c9ace0d1f3cb35359e18020bad078a82254aeda2a94bcb3cca2c3e7a76bab4b3c7ff4149e46670707831d4450e0f1b04fd8301c168e2d62bb33c247caeda740ab333d076c8415466784ea9699af4cf0af539235699e1346173d04879099c9da26d92b133c22a499554267ae339cb44db255c67aa5d9519cdb260b8d0f9f5519e90ce6d9305c69676af0cf0bf106f887f44441948678bd282d7c11525fa70bb782e34d7c55fa793f092e9c134e0af706d3823dc132e41a7265582e3412ed4ba7a1d39769cd7c60b8d06eb50e9ed7c60b8d06f35769ea34e0ae732d39b64c171a089eb2d3daf8c111a0b8d07879869c99567ea72d235469eebb66be2b0d3dff6cd7c541a784469af8afd4f3c01385d93b6add4f17a50fff9b64c111a52a7048287e142f0a177705579ca9e16c2513aa953c923410ea1fff265385ddc2f1a08bea653c5e943ee2172939139229cea7a0927222e952c2914f1fff3113998ec199e5c8b050482d8c3ffe3d2d3c9395c74a9627d7922cd820bccb0e0c13040987c8caa4e0e1b04ed99e8c1b122dc70f9699cb2aa4f0b7b066385f1cfc4d7927850d82c6c1c360f1b05bd8331c2f8e09273f13c5e9416c61fff22cd820bccb0e0c13040983a943e460c150762917c2e44f1fff3cc882efac44f17a50fff85ce4cc760cceb613d009ce84d4c278fff9af1ae84f0d8d3d859942cd94608630fd1948f417861fc30bb9820cc6ef9402799a88363410e608330bb58218c3f460bc30fe18c6f2f78f1fff0f9e9af1efa8e08bea5e3c2004174a1fff327e90accd0261f730479833cc1466093305998342c3f1617b304958313410620cf10758832c417025b4710605bb1e174a3b35071e85cac3e5608ab0555820cc146609330f99826cc2ee60b8b0645829cc1bd6173319a88de54f98a7f47067883ac41962528110609431e14321f45057c82b92fe8f0801060485f441ba20b810444837a47d9a09b9050c56d1e1cd21f450572823e42f715347874693312c68f2a43266250d1e3e7a0dfebea3c7e34ca166ca3040082e94f98a70b331a182e04c216092907148cd44ed0608731978820cc66215e47bb2382b34169a1f5ebb23c29dc129a0d76b323c2e941d6e0d85185e5691e2e7a4cab0426942eae48f09a3056b9521c1e360bdb04939be1c2f8e0c27070d82a6c14360edb2423822f416bd48478573835bc1dae0b5f068f932accf467286b7c3c2b9c1dae096f05af835bc117a0ba5049c828fc127e0d1f265582d8cb9163d2d22c387c8c10260c1312469961ec50e0d62a2c3c2e94175a0e63053182a74f90e08dd394387dc4160a0d6338c58de54bab6459b331d95c7410a217cf04679faecc3b97287873b85e342fbd6287b8c58de54bd757c8785d687ff4103a210304de5d21ee31660faaa43c2c6c19b6090705838291c3f8e27e105d697fec107a0e6304b18228c1b06081d04619d5b4f60e4707845e8277af60f348d060082824174a5107066882b44154e0d57066b8375c1cae5a6317aa83414132e0aab0bc6820c43e664d6d38a15441e117a0ba507378339c14de175f0b9783414e00e3b35071e85cac115608330499826cc12160a733603829dcae3a64bab603c3024174a083119a8833c419620eb1044494a043e8a0a78b803c7e84c9760a771d9a88104f9895ffb8573907ec16be0d1f2c5d824fc18120ba506b18f4b416c20a610619828cc1d660c8b05b59722c188a0a45068482b8c10e20b053c2582c8c17f149fb86008282419a2080904cb507ee18020a0905d29f3ec19a20ad106ab87d5c126e1f37066b9698c132e0e8506eb85e34de06465cbe7dd8dec1ade7b7b068f82e94995678fb0742839daf1f768fb3b8e8277ad1f7718b307d829bcfa3a17b6b07dd4e6c6f2a7d0b37ce82d7c1a32) (ReplayFast.packedGroup 6 0x39c906739d73cce9e0ccd04d382f9cacee09e707469693ac5df0bad3a7785fb41c6e0edf29bb837fae9df68ef3c779863c199a0b3ebc77d55dc1cbe518eb477c255c2eae17d70b9b832dc11ae0ccd063a9d73cce9e59d72e0555dbe174a1fff32b7835442eae17d7041b838dc9ade08d7063a9d73cc8de0e85074b535be174a4667058291ebacadf0ed7071f820fce2dd596f846f9db3ccd9e558eb8b7d85bc491a646eb0b7c7ed415ce7c6f04828243c722e17a50454831d416be466730a782234163e17a5059f85f4c1a7e4e96be37c7ffc8f5e46672c1783a3c18ea0a0eb237de1bc121e77aebc37c20043ffe0c8104b387d9c102e0a172f579199ccd9e61e73ae78269aef5f0ad72c17838fc8f5f612f056b8343c2f4a1fff2f578259c2fee086f063782bbc103e0a1f2aa7822a4e25e17d30446906bc3f0a55a30b9c8353c10ea663aa0d7c7edc2f1a176eaf57c7ffcf95e08ff040b83a3c133e0d9f2c8b833fcaa9e09d533c782234acee1fa13aa75f2be2f4a08a92b97828543ece080f072f8357caa9e712f0be98223410ea663b0ba785ce4842e1f850bc2831dce54e0b2eab97c34fc15ce0d1f0bd29e4bc121e6af7267b9c4bc167e17d3043a9fb6ccc761fa1046785ce4b82e1f853a435e4be13aa712f062783334c3ad712fa8c782234aa9d612f8fda82b9c15ae0d0f06b785e94722e08a9063a8243cd45e0d1f2aa75a8be111a0d1f0bd282cfc2fa60b1f0bd2910bc1a7e0b5f2ead8214468e67216a217c2d7c16c27696ac17c7ffca79e0a150fab821bc153e099f0bcf8317c8f9e09d533e782e341e3d67cf843a9ae128f9f0e1f3ae7831d4ce9e0877309e8327aa79f4667058f9373c3fae0a7f33679db3a9b9f0ed732e75d73e159a09e12b3b5973e16be69cf3613838fcc39d69cf9c8b838fccd9e5e473f675873e722e4ecf3f67d463cacee09e1057b53b3e159a0e76bb67c25fcf69e08deb367c2e943ee20d85316785f9c191e0c7f226b87cfac59f0a3f0400836b43ffe50cf055485fdc101e0e8f0fc78283c3e7a0c75332399d3cbdad50cf8fff9fd3c102e7bc6bfa7c7cf415ce7d472b4782234137e518eb3a7c25348d765676bda7c5f9c2fae08ef2ea752d3e2f4a1fff0bc29bb1c155d434f84379addc143d5d4f8fff87f5c96ee087ebaa7d5c5cb2ed554f8fff9e93c13aa664f24a79af8c186d494f8fff9853cd7c60836b0a7c7ffc1a1e6be30bbf823fc15de0d9f043f9645acc9f1fff35f18205af49f0ae731275693e2f4a08a9235d82f9cb79a09e6b127dae3c1a1e618f076b82c7c1c7e0b3f0bd282d8c3ffe4f8f0ff1823fc2fa60ccd2b3b95a3c15ee1f852fe69b25c8f454f8faac79addcad1e678f8bd287ffcf31e1f850bbb5ae3e2f4a1fff06a88255c2fae0837071b85cdc11ae0cb706669899aab1f1fff043f9addc1afd798f859f87ffcb2ee4577066685ddaa31f0b1f2a6b5863e3ffe0cdf048f83b7c11be0cd706ef9b3daad1f1fff34619344c8bee77f7324794a3c984e0cfea947df23c2ffe7d4704df5f23ed5ee09d52a479ebdc163e64d6aa47c287cde1d648f8fff8268c811e0c6f05778207cd5ee6d930666979da811f1fff2787823fcde1f602d3ffb53c3e3ffe670f37fb9ec3ace1f1fff30169ec3e117e1fff2887823fc186e0aef06cf833fcb22e660f36c9828a4cfc665bd05ed83c6c16365a3d34bb85d34b7ee0bbea887c5e94db2608a9330782d5c18de0a1f2f3b833341cdd660fb6c999fdc1c7e1fff2a07823fc186e0d9f066f833fc177e174d2b3b87e84d0264c96aa07c3004ffee0c41066b82adc199a56770fd0989b466a25d433c335ffde167e0d3f37fbd32ac199a6af6bbfbc2aac7f0270b2b3fbd89b466a265bd2dfbd7394f98a0e61043087f4c18660d330419828cc166609b307558322c10567494a2fbc3bac1bd617eb0419824cc3e6609b30bb9838cc1ce67f7caf7bc21cc14e608330499826cc1c667cc52c965ebde89ae6c2717915abde174a6be3048f83b7c11be0e0f0673824e4d9ef64d7267bc223489ee0eef35f1829ba89ef27e105d29b64c11ae0adf06739eddc2ebe57770faf83534b4ae0ad306c29f51aaeef0ba5057a83a14b2457b779a2a9219cb4ad6b7786669535a96ef0b7705669535aa6ef0a090666955dc13120917044b959dc847a4c96aabbd79dc82ee7656a2bbc2754139a5977a64b959dad2ef1fff0bbf823fc10fe6677066f505de14fe097f2a6b579de3ffe0aef05f78207c9dad5677869f999de85ae096f0bd2836b41ac61fff2b5b85db43eda0f0304418320c15060d17078b82cdc3e6e1fef0fbf822a42f4a5f6705ff85f4c174a17a5350b833dc1d0a52bb0bdf903141d7e4cab041e9e6dc17ca17851ec0836bc1e360db104188301ce5260b3507788215413662c410bfa5e6de679a6b3d059a85cd41e360855064a82e1c77420ead0be6828b4bb260b74ab5bc28fc174a1fff34eb87d4c11a60cd30569829941aca17650472833946f2a0eeb04f5837ac10660a330499826cc2ee6090b0515825ac19160e33045599cdc12ce0b6705ab93b5c15dd6737840085e941b5a39173feb930dcca6e0ea906d487e9c189e6a17075b822a4a57647230447594dec05a0d1f1d9a82b9c167e0801060485e94a46e0b510ba887d441d4e7217382585e141d2e0a5725d4833c413f24d2d369a8250aa46f0c0105049015c1822423d3e6b82542986f17a506a882a9c2f2e1f57055b822a42f4a3b35201b87e14b75a0996a01bd6eb4b5ad7fd78bd287f9417ca090f39eb83544154e1f572d6b8ecd4faa60b39062b5cf5e1a3e0c0105048ecd49bae0c11050891b5a9baf0ae7326b9082c196e704b259e9675ea7d60e96b4ebc9f841dce0ae71c8b9875e1dae4ed704879bb5abdaf0d8d04475bb5e1a3e66d6a76bc255c2fee086f2a6b59b5e15ae68d6a36bc2a5cf9ae0a50ad6bc28243ffe0a89061b927ec705a0ab6a16bc31d4722d7cd7862d8396c1c360f1b05139e45aa9af083f326bc35bcf1ad44d78f9e9f51af1af76573dc09a35ec2ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x65bf07418260c15fe65db049c9d87ad77f0939251f52efe174a7dbf056f8377c12725d1ebedfc2e94eb7e0aff049c934faeb7f0ba5049c9967acb7f27e1251f516fe174a0a7f049c98cfad37f27e10687906fc147e7ebf3b0f506fe14fe633ebf5fc7ffcad7e0c372d5f87cf4156d56bf8fff92afc2efe43472d5fc5e942fa67cbea55fc5e943ffe7a573e5f85f4cb97d7cbf84d1932fab97f08ff06cf9acfa997f0e3f05d698cfcee7e1fed044b822dc15fe47a33b0f85f1c1c360a1b279f82754b47a5676a79fc22f41bbd773f876b87ffca67e0b7f06cf9d87cd67f08bd0fff965dc19bd533f8773904fac67f1fff0ff387f5c10fe097f209f534fe1b5a0d630fff82ef42f7a087d070b824dc1bde1fad07369717c16fd413fa51f85f9c2fae0c8f054f83a7c18fe0e7f3b0f822f4174a561f046f528fe121e17a506d68358cbabe176d07818220c19060a83068b82cdc3fde0a5f3eef8277c8cce0bff0be992f7c19ee1f29076687e14e42e0ba5045e82c146eea6a9306b08298470994bdfa38382d84d7da17a526c99899afbbf0ba504ea9137c17fe0ad3336f82234159a094d075f833dc2f7e0d850bd185dac15d608330f9987f4c10e61fb33e6297df2cdbf56770fd08dfb4ce8a0ba30bb582bac10661f330fe9821cc3f6674df04f0833dae9bf66170bdf831d4ce9d44df8bd285f4c199a56770fd09837ceb9e0cf6b06fc2e942f4a0e85063a822a49e66674f0bc285efc818a0ebf06d7836c4e52608312f7b9a76cb9260e251ba05757e100217a53e2f83a0412ce1f67060b9d87c117a0ce7212f85f4c199a56770fd08ecd42e56083304d9831d4115275cf279999d3c134e178505f38279c14ce0e8d355d5097e3e7a0c96be2fc28fce73d5c5f8bd29199c13fe17d30454821d4174a17a5045e82d841d0a0e0336c9821ac18d60a6b0446820cc146609330fe982fcc11e60919068c9e06cc3364216b9cfdd67c12ae086f06379d87c117a0e6f0f9e90d3aeb3f459f068f9967e117a761ea2cfc200418120ba50bd29747c1b020b510ba887d442eae08d73b0f95c7c1d2e0acd0f94959dcbf9a1f3d1d9a82c6c19360cb70b9587cac1e360a9b0be987e14d42e083305198249c1c8e569710c38242c191609c3260b82c1454760bf9052b830643f4a337cab8fc7cf4766a0cb70b95833341066567704d987e84b25a0c7533a794faaba3f0b1f270f9787c1c3e64d704469f87c174a34111d9a835341d0a08ab0faf98d1c2ebd7e1f9a2a89042bc3f0d1f35bb9e95a9c3f0d1f3b0fc3b9cf43d561faac782b4cb2dd461f856999b3af43f0c01050482e943ffe576f0fa982b4c2eca37950775837ac106609330bb9838cc11566bef0620835441d120aa70bcb830dc1a6e08b7055b99fbc111a0ccd36c99863acfdf6e97066b999dc3f42718ab5f7d8fbc121e0ae7056b9ba5ac7df1fff34f785dfc11fe0817041b83a3c1b3e087f066f833fcb75a678eb4f7c5e94115249dd31778259c3ece17e7050b82c5c192e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x74fefc80c25bcb7fe088d068783b9c18020a0905d287ffd4c020c41074482a9c3eae0c37049b87cdd2c0209d5066682b34156e099705698361412721f3d26e76580619ae08bd35f169806174a1fff6000a6804160674ff0fbf66806174a1fff6a0082dfc102e099f049c9d6fcec3e0cdf0f9e8ecd419fe08ab0ba68273412660bbf045f85ddc14e60e8519a894d1ba8030ba530ffb200508020a3f3adf61006174a27e1209f8377c15ee0ccd230f85ffb90030ecd0566b800415be0ddf1a089abdbc00346670bff9abfb80031fff06de85e7c1dfe177f05d2824e4ec3e75bf076f83334868d5bffb97f838fca7fe0a8f22df54ffe1a1e0ed70fff927fc16fe1f7f04cf8367cfefe17773adf87ffcd2ee09e1066f527fe1dce0ba520ff987fe18be74fea0ffc2e94175a6aff0ff682c0c15fe09393b0f822f41bbe75cf257f5abfe4fc2413ea57fd53fc15ed72ff85d287ffc1bc20aa70bd38205c142e0b173a7fc24e4827d54ff85d287ffcfefe08e70fab8303c153e099f0bcf8317c12727c5ebfbfc3004141217a534df824142fca0d0f293f831041d120937069b83024174a17a5049c9d87c117a1f3d071e8ecd419ae0ab70b9587cac11560aab2b3b85e1410660a33049987ccc3f420e5704d985dcc17160c8b0539837ac2e667f4719a88de54e1ad527f877382e943ffe45bf323f82dfc1272761f25a79e95ac8ff0e3f05d29a1fc1cbe6bbeb43fd2efc174a0bad05b182754acee5a3d050d8386c2f8e) (ReplayFast.packedGroup 1 0x5d287ffd5a020ca90fd385e5c17ee0e8f06c787e3ce9fdad01860482e943ffef90106a882c241d4e0b97041b838dc2e6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| pos 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| pos 102 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| pos 102 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b102 : f 102 = false) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 76, 79, 90, 113, 145, 168, 204, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| pos 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 204 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h76, h79, h90, h113, h145, h168, h204, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b72 b84 b102 b103 b106
