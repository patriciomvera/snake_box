import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177464438922)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 59927477723179) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (.fork (leaf 65425170161715) (leaf 65424633258023)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 1712209)) (.fork (leaf 62127843434513) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488))))) (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603545)))) (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7181459523) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202601))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (leaf 4325683))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4489695))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4489725))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (leaf 942091))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x29b23ffc9a9884b0072b83a5c0efa0f1643c681e4261ec12150a6c8fff26a0a115809140e4f074b03afd0ec40765987b0485463323ffc997c851c028e81478147c0731073303a981dfc07b803dc81f000f8287c303e203e381f1e04880244831b80c700f77429b2277814dc87ca42ce0197091ea885f268e81db112bef38a0a6c8a6e45179340d129e05460824236390d9086ca435701ac40d6807190385072090e402e5f22488188062ce44c207bf23dfd0f5c8b278681053644ab933807b34ccf7129d0665089140f7f459383df98337116e08008a6e428c828d80f5c87a55d1fae5280cf28cf6465f819880d0a0cde26722237811ee081644bb09ee8200211f133ec88bf5d53053642f2858690bcc069a469b234dd0d3a865e065f81984198e066603360343c0d1c0cc6053f218180c063bb7422a318580f7a8aee1f582bb347cce462e435887209112e43f061334173a647b32ed1cad31ea1ffe4cb6473f21ce10b383a3e1ffe4cb243b0327bc3ac414d91ffe4c9226562305c987a1fe20a6c8fff264b03fb80e7c07d204ef128091f7c961a43fd234dd0b320b37059f019840fdc8fd643b9219c4145e11327e73111125c221f890b383ffa1ffe0fef64e007e0829b216e918ce8fff2622931f50b920bd70320819080e840ec703ea03fdc1fdecc3104ef91a7c3f0531ed0f152fba98f0878103c8cbce853723ffc98d8875603b021d989862074944af81d610ed0865c6ba30fff262f03fb80ff007f9073f01f481f4c4c31029b23ffc13be48fa64bf0fbe829b3313c988e05364633b3119182e064007fb0277c82ca0a6e43f132209858b265e0a6c874526242277c11ec07385f9b0e8fa61e072987d7cc3d8888cb84829b23ffc08740e4e072b01cf90e80074404ef4b84829b23ffc9862873603ab01e040fa007d243ea03ebc13bd2c9a0802848665f5a2898979c4c0644138247c1d8c0ec70242a14d914dc89de2501217982c34875843b421a691a6c8d37434eb23d50a320a36032f032fc0cc20cc7042f81d411d3c866c033c0343c1a1c0671035403318806a11320909c6e2a60021d049208853644ef8255dfb5c14d997fa8bd797ef053665fab2fb00a6ccbf647fb0277dfc344446593414d91ffe0fee03f90277c9404c98a97a3053647f38277a5d0444440b728c6647ff92f3897c24be045eb81d041d8d2f321fcf2e821ffe4bdc43b032f603b443ffc97ac8fef43fea29b90cb92f3614dc8fff25e8b2f350cb92f1a1ffe07fa4747c9a083c7464e82bb4bc583e281f541fec0b77031b12c447f741fe65d4d2f0917ae42140a6d05ba4633b2e8097608610030883fd897368536453b844c919be8671432f019840cf00660069bc667a5d623b189404ca7f97370fff25d203fb81f4c053647ff83ef9145f23ee0802cb844209057ea5c643ffc0e7a0ebe03f921fd65c243ffc972a8e6e075703e990fb32d2a97268ff67d450fff25c5057e897184b2607f7123ec7df41d0491f61ce20a6c8ec603ac323d510be0a2f84234b7c439e01d780f1207d003e883f980fe9262e080085b965ada12c409640967039501d280efc078003c603c7c0f04cb6003b4a14d914dc8a2f0793325fd9304059c051b03bdd91ea877a442f8c8d04cf429b90b3a48f54793219724e9416e518cccb4a45bf818e40e86076403e401f600fc287fe4537219700b384b4b42bac8bda36eb84d820021215964c8408043b021dc0e640735073f928091cdecb3607472167091ea885f0b0d21a690cbc0666114d0575030303a390a6c8a6e432e0167087a2481d43942217c2c34869a432f0199812ae114a14dc85b9463332b5116fc076103e281f5416ee0636258883b9912be0fbf42ce923d55e9486b04358838f8200ef3720a6c8a6e447b03efd0ff8865c02ce123d510be05760517814d912ae4af9257aa41210d9086ca435881ad00e140720222c088ca319c29b9146c46334577478c829b288c88c66c63b4cca01848186c0fd7656c03f79164e492b207b8b9c973523af84336a19b92c08865e065f8198414ec0665068b01a441a5e0ccf2078440c9f27a1ac40e140e36890b4ad043a903dd893081ef208008485429b229b99530840a0457811600eaa0eaf650132a880e90859d04af923d55e94961a43582359d1d9e869a469b21ac40d68065c051b90f458698065e065f838f81c2e45b84e6423a7d0d080d0e0310108140a281bfd428521d39099a0a6f357305364517858691d9e869a42ce0197891ea866c042fc2bfa54a22a580f98c95a1f6d4a44654283e5c8e5e8b262482a14d91f8c961a459782cd8145e0d3743eeafcdc3ee529f88e5ec8fd02cd02cb80b3ab90a8d04586a08008a6e42dca2a5c0a98054d02a7010140b7a30fb2539216703ed523d510be07da429b229b99406076e44ab815d894cc85460517c97f829b229b91ffe337a451301464146c0f5f47a721f3515dc3eb05a6b81ac41afc06ee06fb10e601f3c84611a68a32bc2426860306a72353d0cbc0cbf03360347c0d323d9e4236811c21f3c100114dc85b9650122a5c0a98054d02a7010140b7a0f9743ed219700b3848f5442f9280c0edc853645372255c0aec4a0f432c014e414ec053c0909b25c07cf6497f46a721e7508a8854502a301500146c065e022483d390cf0069e069f8134509a484c1025c01f3515dc359702fb103a84eb414d914dc8a2f24bfa15180f9a8aee1f582bb3469ae06b103773f11a2678a6e824323ffc931849ee422b0247c1c9c0e9703b021d6114dcc9ef03b42197092ae853644ab8f7110aed1d3e0b381da2080085b947ff92731096204b204b30259c0e54074a03bf01e000f120f1643c681e400f04c9db42ce0f26a47aa217c1e4c853645372197093a4076944abc973829b229b9146e434c24bfa145077bc16e918ce8fff24dd22e3c0c82064203a001d881fde87e064dfa16703fec1ff514dc865c02bb103a5bfbc3ffc936c073e075fbf3aa4d8a1cf00ebc07d103fac98ba4d121d480eaa07650767a29b90cb849a842ce0eaf8757a6fc087a207484afd015da3b8526547e1d267e1f2d1a0618cec1652492b24910c800ffe45372f73492cc8a370eeb0b2624c821d10923a859c1d1d492442ce01674370b25661caf2412926c1f7a14dc8fff051b014640f54c0531ecf07ba247e8f96853723c990a32059c91f70536453723ffc0ec007c203fd21dc992a88a37059f112ae071c14d9145e323e89ff05364537214f02426c8fb46a7214640cbc0f5f433c3a0d8537216e99260865c02ce125690b941f4c43bab23d50e3290155e95493791fb3f0e24a83f3a853721d2512bed74614dc8fff2499a28dc3b941001090a8a6e47ff81158115c08af022c011641d2c075203aa81d781d7e876203b28243c1d5e8ecf432e016707b34b05d44af815d63b84167234dc3ffc0fe4c8fd0fed0fff249781fe96a0f1a061ffe48fb647e016703b94337d0ce2865e0330819b00cc103c68d371cfe1ffe0fbe43e601f800fbc075803f14916829b21f300fc007de03c1839bc13bc472f459303ddc22220eaf07df839bc920a853644ab924240fb88b361f8d3dc460f82484d29ee44ae24b63f1a08740e4f073301d040e8a053644ef3f3a82ce473f859f116ae47ac3ffc1fde07f903f9123547df414d90b748c6747ff92355182e0c1f0308019000e88074603b283b380f200f8f07d783fd80ff289df20b29237d15dc1fa614dcc8da44a78257c7ed81dd61ffc8a6e616281dd5146efa3a1ffe47c32467239981d4c07c15ff307bd82dca31991ffe48bc45bf817000c72074303a281d900ecc07c803fc2444414dc87fe432e10f463b443ffc916c8741076303fb97fcc3f3a0a6c8fff240ea32b8195e0658029c829d80a78053d029f0484d7cf60d4e46a7a1aa10d52865e065f81984198e06640336019e00d080d470687019801a6e0ce62449a1cc81cce0ea723ec07c28200216e59046c838242b92219096204b2072b83c9987a20769421a899ea435920bc90d84880074783b3e340c1001090a8a6e60b0a22b8115e0458072790dfd79fe0519051b01d211d3e874e560a211f10a10b0dc17570614821d41568200229b90b72854604af9217d152e054e039b01f690edc84358a3548595a8121ac48d0a843a0727c161874703b3e335429b908ac0e4e074b81d580ed0c84e44af9196c3a4c29b92c344847428c828d8146e3daa0e930a6e63e4a602074402e57188901d3509a484d15ed381d418cb20e9e4298069843a6429b9151e05452413120c108ac0e4e03ab4161a41721cda3e5458689054843a0727bf3a9ff301d6482cac7d11d1d0e57074b8ff983c243ffc0e7c0e7e075f81d801e2d1f2e22220401424323ffc90168411021d012401c9e0e57039b039f9858a0a6e4394a257c1d1e865c76490fff23ea120141d7e0760078b47cc8243229b98fb88456048f03a5c0eac075a63f1a28980a8c0a8e1cd0a1da16ba28519051b01d411d3cc6310230844c88fd6075d5f8ab03223f442c9c08e042bb7c9505ba5f8aa1ac40ddc070a7edf0a6e63ef10b140e92895f8f930a6e432e07689ff311f600f0807cd8fab075203bf01eea39fc1d6637243ffc1c9c41560e7d053657e001ca10aec0a2f8ecf07c203e940cc9ff307cd824323ffc123c07605f82a67603b443ffc0aea47be43b022bb83ad414d98f5809de07ff91ee14a741f060ffc0fff23da3057078b43a380fb40fff23d7a84a47f743ffc7cec9bf01d7f0fff23d4b166873f414d91ffe479d428e01cc80ea4077e03dd01f090f8a07c804efc6ef853731d650cb80aee23c5a28980a8c0a370888810010f7a415c22e92203808100e7f03a1c76787e745cfa3c3a13b00f7a07398b8f111103de829b986fe894f04af841210d9086ca435881ad00e141c825dd821c808922061222611116049ca476220ae03f380800848563b5222b8115e07648b91476743a191b743ba41001090ac73f443b021de2ea410010b728a9702a701db965700f9e47a7210d5f83414d91ffe0fee03fc01cf81d7e0f1603e081f4813bef9da0a6c8539053b014f02426be7b06a721aa10d52865e03308331c0cc8066c03300339a32d51cbd0fbcc73a239c8ff383f2d1ce115dc1f960a6cc689438221ab80d5a2f4a03b8a28bc0aed18ca8dd887bc6377a15d40f7cbfce442f814d914dc8f96432e11c71144c0514028b028bc1ebc87a65871876d8242a14d914dcc6f622d5a28dc0a320a3603b6a3d790f4cc631089911c052c3485e6034d234d90d3a865e065f8331c0cd80678068783438198d1b8e78fa41781d1fae5280cf0867a432f0198419ee06a1206f44c185372484d0c0c0f966341af1f40a323d7a0a6c8f96610a384da0b291b910aea41354537284a50cb846dd700542c58db74035023e211b411bc091752494038829b2255e317c29b98d8c894f02a48151812be10486342a3b7d0d9486b1035a01c280e4007705fe731a0588b044c2042f89396266d1a7c1dbe8a6e6340a1970146e437f6357815d88d76161a83e50a6e434d234dd0d3a865e03308331c0ccc067106630472033eb1a8e10be057605372f5ad2c34869a469ba19780cc2066603388472008aa84545b460d550c0fc29b98d02865c02bb3802853723ffc1eec07d107d321f3182ca42c5076f2257c2b680a6e43e72e1850d62415b432e015da177c121918ce8b3f02d03f35853721525c9e514f47cb46b6c69bc3ff81f6c07fd029b229b98cec894f04af81dd913be462f1f8d053647e3227780a6ca12903f52d35c7fb6885f1ec82255c145f116a0aec35090cfabd9d8b0d0b95c744031121ed3813451e8c8f6e58c78130473b0b20d3e990576232bc0e982002fb782dcc1001090abf8708958115508a8beb64493840fda6c43ffc1dfe078a078ba3c780f2446454793a16703c1c4e1814dc9fbe0793a14d913be078342bb014d98428dce20a6c8a6e4517918cd146c3bb043588fac07e7511387ab5173029b419c56274c48e8b7814da090a8c66428e81478147c0731073301d441d4c07b803e183e38091004890637018e022220f7761e881db18c2c3bb043588fac03dec29b9144c0546028c828d80f5c87a562f622f380bcc161a434d234d91a6e869d432f032fc0cc20cc70333019b00d08069406a3834380ce20cc6172b814d912ae3ed062f8b08ec08e006140cfb2f1ac4f7c3ffc0b289c6002308f7d1300c10010a6c8fff1ecd2255c086a3a3f5ca5019e10cf28cf6432f032fc0cc4069a0342833780d2c45d502ca2118408f8c28013dd0470833f07284cd731e3a2e583f380f9a053643b821d6412af084a0e8a076403b343cfa14f074883ac81e100a6c85b946332e00912ae45ba45bf818e40ecc0a2f021ac49b83e683f39fb641005090c8ac7031921c650e3886ae035a01ab40d8c2f4a422d022d9cfc4217c08028486453723ffc8a7a843e0220012401cae0736073f21030103c048d032e1166515dc1cea899c88f622c92b97d0e1086ae035c086f8633b15781cecc56262b4315ed0e10870a435701ac40dd006ed037901c100e320e3e0318a313c0c8686490617115948584fcd68af245610c6305ba58b1a18a40e3a85cc4357030b8175e05d5037681bc80dfc070402b2215b80b1a0b560b6b0e774593907c2162c319d0c92064815bd0632471ba35980d7421be8ab4b15943588379e2a1c319d8a8887084384a1c290d5c0d5f035881bb40e08071906eb838f80c6286325a7d030bc0b6a864342c1031380ac215928a843f170e7506f246f3a1ab80d62071d8a490a6e4633a3ffc8a588cae032e032d80cb20f1603e101f480c868e3e435881ac05e9442c50ee544cc626bb141c8a4a87ba029b2255e22d5142e2914720962beeec20800853642dca255c88b48a9702a710cc92090b93c436521ac40d68070a0e412eec10e40315f21028184865700f9e5f830f4e829b22bb812ae07cd88b50400429b216e5096204b204b301df812ae099e433c219e919ec865e03308198819be0cff06678337882b804854537215d87b420455422a21de10f08844d1f582245d0d620444049381bb00ddc070a0e412eec11ddc847c572f8edf009e00ef761bfa11c087a63c3e89a6877e03b4b05721e8c29b9899c87ba03b72257d995c15d9b01415d9af143ffc1e2c07d220b28fce92c348d374330819c42390ec420e150d4272943a3f433c219e50cf48cf6432f032fc0cc20662067b8199419fc0ccf066f0269c78ee4453023e211c008da08de89470a6e57a530d310d60854202a2015200d6303a20800865d066b01a687aae88164667a1985f5f416e518ccc45a4306016f00c6a2b46053721ff90cb9120e14dc854608242eec1390486ca48d6315f9f27a1ac40e140e361dd8272095cbf064e0fd0bfe65f5821ac40d6006ee06f7837d80e140e36172f815d888e8c3d321e7c23d8200a1fc115ec446c455302d1c0b0abee60ac907ec57240e5a081e2baf84336a19b90cbc0cbf03308337c0cca0d160348834bc199e35168819393c5faf445402bb423a8537228d87760c205390505766b6904004242a1178117e40c7122f05364537216e518cc85ed02f703b180f1c07d505bb816f80c6c0c6f21e883b9912ae043507e72ff997d6086b10358035f81b6c0dbf0377037d80e140e3604f38b97c88148546082430f4c87c43bb04e4121b291fbc8612035a01c805c9c315f03da23f5d08e004611cb40b9150cd8866d433721978197e0661066f819940d0a0d160348834bc199e394b02bb06e6122a6154a14dcc39802bb03f5d08c243e5459383f7987cc3d9e446b90fec0f68851912e230ec8242a11b411bc43ec432f0199808aac3f0465f832f80ce064561ffe068c068f81a661f443ffc1a2e0d1e034c0157416bc15ca87c619b275f08480432f420c8537215182090b93c61e981b290d620fde435a01c2877609c82459381c8062be3f5e14dc85467d950a6e451bbec982dca319916fe060c0306830780ffc85364537228dc146c051903ba21eb10f6c8957021a8fc040fd08aee1e0fad35c5d9a3eb0572f81ac41afc06ee06fb015d8873007ec423090e448756bef1789d3ef261d1219780d0c050a4ba5211b4099a438509f304004332019980cd80684022aa6450729604f9420c04458200a2d1c154c05b85f978e76d83dc46e60a6c8a6f029690e1409f089ef422e01184097007ec479b2cf0c8dcc1a110d0a865e065f81a18199cf8520a6c85b94633305c9867e8b7f02e001834183c074303b201f85869c895702bb014d90fd08aee1e0fb091076d0999417668217c0fe086b1172f81bb077609c8245179099876f807ec572401ed972d0423b5d7c211c00cdc865e1d0b219840d0c052d0667be149dd82b938e4141dd1568cfb2618ceaf4a5842a1ab50d609cc8435701ac40c500719071f08968321c11c1d0b50cc4860a8a96039a01d500f0207b807d3814d913bc07cd47cbafc35e0fc15d9a85c10010a6c85b94258012c409640967039501d280efa078003c12277c0f08853645770f07d7e6442441db4266505d9a085f03b4a3c3d0d622e5f051781bb077609c8261330267976f80786433c233d91dee865e033106a9d08e00cde045f3d9e8888810050b74c1ed2176a2a78153e073503aa81f5485e885751db421ac40ddc07cc5fa20564a178223d80f9c95b5761107cc43e722bb9bdd410050b74c2c0425a812d812dc0e56074b01e38103e13861db421ac41b7e4148447b012190a6c8a6e451790b1524268d4e4354219780cc206780330034dc5cae161a1d100f1f40ef2877c429810b11143c84a504a3b54ea0ae85368537214c09c241634156c15920aed0aea080084854457022bdecf4fce4b0d41001090ac2196152a21d810ee043c073f8f94d854c31e3045321ca110be412c039725869099c0d3648d53da18cf60666820021215852888ae045781d84852c85364517810d47b3c866c432f01a682c3503fe0e909bf07d9342925f640536a142adfdd851cc0fb850516111ab48d51d0a6c853e029d012a883e2b1442c35424a607d8dfdd086a427f1f9d08de35a505365e0fa2bb85d9a42441db4266505cbe0fde435881bb077609c8243090188076f807b44238109981fae8b271cd4858110a720a7684c105ba430c82d1c154c05cc45e3be5985938ebe172d008ff5d0b219780cda866e466f2337c0d020686065f819840cc404f24d6f21a14199e0cf6201a8f1ac27d414d9848a853e1bfbad7f8899508e9bfbc2bb85d9a2f3f1db42b97c0d620e361dd83064ce4142c9df6ac1215086a3569022aa11516ace35750909908992c34869a469ba19780cc206640336019c47d6c903f0493b4e282002121571a63e261ecea19e10cf28cf6432f032fc0cc40665066f40e2829b239bc1d5e0fbf21032255c145e04351ab48d51c6ace35750909be93833721984199e045442268225deabd080c76fc16e975d8319e83fe885f1c281054c79f410017ca2961a434d234dd0d3a865e03308331c0ccc0671066304721ea44f245f13cf89a06ec14d90a78e58a083b03f6090a8c66428e81478147c073103a883bf80f7207c30244012240c700f775ef2214d91ffe085f20d2a179483780f7f5dee8bd282c3485e603b621a691a6c8d3744ab828bc0cbc0cbf0330819981a1e068c068f81a640d1c0a7e45af018180c06045442b4015c9112e15760a6c961a434d219780ccc0d0f1e7101db112ae0a2f20d4029f91efc8606022aa11040f7a8aee05a382a99cf3414d9145e0b277db73d9a5e71014d90ed88a2f129d419d9ddaaec35a744eda1332806b1037601c281c6c3bb04e412b97c83121ef60b74b167431481c750b9886ae05d781c100ac8858d16df3b7c03d72c48c8306b167597fbee587bfa2c9c08e00f7e4cfb246e5186c04c50263011707cc21e961a1e8689432f019840cbae90a164e3dfa82b28f2703e5014d90fb40f26074703b3c1f6c07fc03ff0277882c092134354219841a6e161a7e7505365e6f81dd912aefce215dc1e120ddc0e1e790b0f2707e323eda0aacff9839cc1fa915dcff9a0b74c14d42e501d100eca07908201053660a3212c01d2c09df03c1afcd8793cfa148280320a42f283f196a021faa82580782209983e5c82728575209a0fb7829b239bc1d5e09df20973f3a9e508a6e82432123059e4abaf42ba839bc1d5efc26090cbec9587e90430824c848c5821048660852c1f9822c04844241b045108e80492436421b290d6206b403850eec10e40c57e0d84c0c97cc104014467010550d5ab25a035701b085b18120e505a2e5f7cc93e24435881ac00d88070a1ee1a12110906ae5f1f639d8487d7be9083362c741f14c1219125e11a60a6c853e08e4253ccb024343d0d12865e0330819740cdc112b7dab065d066f8353822561aee4882351682fd06089df8bd6b853721b201b9c0e3e1f3fba0b828a0f679f5b22438124e3eb77aaf3e1381b7108f0899014d918ccba311f9e030590c14902d02fe1033d20600c8e1f0091988633231dd78e2aa2a1ffe07e6606307fa8df42e5f8a5eae5f9f860816829b229b9814e34e7205d902f90a8c09de8141053644ef0ffc2016414d91ffe0a261f1e0d4097c5e06b10364102c4145e1dca08028486429b23ffc7cfe34c40241a12110f548a277fe7071d471f21ab80d6206ed035801c29cd1c14d91ffe4093451301458145e3e3c1a8121ea90ee4be2f035881b21a62429b91ffe402c451b828d80a32077243d523d9d80a63123089910205242686a85e3ea19840cc0b95e08008485429b210d472943a3f6035219e919ec84700330819880d120cde023e222fc08bc0816448ba13140a5a19f6427a8a7e8200214d91ffe394a1d1fae8290cf2867a467b232fc0cc20662034281a2419bc069602ca2118408f888de0236820597f0a412e0a6c961a42f301a691a6c8d37434ea1978197e06610663819b00cf00d0f0687019c40d500cc608990484c5cae4035023e2237808da24920825a26790a46050614fd04004242a22fc08bc0816448ba1314330c84f6133d3e3c1a812f8bc0d6206c8071f0ffc87e7485e50b0d218c90c62869a469b234dd0c240620032f032fc0cc20d0f035501ab00ce206a80909900412264fdae090a8536463323ffc0ee4b4c40241a12117d9807aa5f3d21fb90ddabe7648e401ab80c08060503840c57c5c9c0fd647b3aebfc20260a7e463ba148c7e1e19423d283d9e0e32be2d1c6f0a6e47ff8253c0a9205461a8121ac40d903e7f1fb6077285372ff587fbe3fdb432e0fd550a8cfb360e64075203dd04445fe7414d913bc0ecf03ed03a39fe741df80f120f264537219707eaabeb042a33da585372fe307f523fc445130ff1d0cb8feb214dc9b8544afb91185372fd0c7f783fb843fa01dd112be3cff0ffd0a6e43e001db112bef95a14dcbfb242a30fd540fec07fc7e8b0a6e5fd601fd80ff8077644afbf459afa0d4090d62fac2090c8a6e4633a12440a3807c503e40123818fc076d44af83e590cb80a371f1e0d4097c5e06b10241a1c0c0e0c0b6f5fa20fe051bbc8d66071b818c5163c2d9a2bf43f66428e01f140f90fe1a0c0cfabe7eeafcea12ec0523053f2140c4f74100573468acf456721c210e12855403570357c082a870403813e4c8b0d234dd0cc206710354044c9fb3c2b3d159c8aa751c73f3a4b0d234dd0cc206a80909bf3885372fd0c7eac85461c9e21ac40d6006ee0385038d85cce338242f281f280ff807fe7e753f4942432319d78308b3f02dc21c110e0c86ae035881ab40e1006ee734707f603e501ff00ffc386042f2bf3a8537232b80a92065c03fb0e1810bcaf7ca1a1eba250d1305767cab0b275ca905767d271adb5ca90576709b0a6e42db215242dac29b912be34d75e9504014243216e918ce85b84df3a1c1173b686ae020e036380e3a04154427810a40ac885d208b4216c016be04924321a24bc0c90887e168e0aa60adb0c674383038f87c2c42d60e180e36726505ad122f05767ca705767ca90485448701129f6e444441f2e0fbf7ceb0461624f040142432116809081d2608008678433ca33d90cbc0cbf03310197419be068603428337822643df95efa31289d0a0400832ea32f90cc0865e065f819840cd806840687019c42df2f7e6083ae862090c871d439021ab80d680704036511b6825d012e5734c111422941a690d3a865e0663819b0198c0400429b2255c5c8ab1530901053644ef8255dddbcfb2da814bd29f3241ac5c9e4fb1c8244c9b8537428bdc26c36390d9086ca435701ac40d680719038501c818b3c10010cdc067a02692c448083408e77b3d04257b3d04004242a245d088a893f0417bd9e9c9e3861829b214e414ec053c0909af9ec0d5086a943308331c0cc00ce60895b55c8200214d97d268539053b014f02426be7b035421aa50cc20cc70330033982256f5220a6c84350517b5b3847b015d9f45c29b90cb83e440c61053644ef01fa50fc48aee1c26bc8c8200a16e9153c0a9f03e881f59ec24121914dc84ac025704928c5885368200a2b3d159c842137713e554b0d21a691a6e869d432f01984198e0666033883318239019f5022a21135f2bc16e518cc85ee0ad129c614168c46d8b3c9f05300c1b090d8c86ae035a01c200e3a071c62cb0aee09b10564844bb52a9e7f87ca9df93d6b842fb50b873f81d0d901c3abc1eeef5ae0d900706071f395285b7a2af85b3411f90cd8865e032e81a685caee986090c8e36438e26d010d6206b4038301b18d7cc16e90d5a8d674e6421ab80d6806ed070b8b97c159e8ace455382f1c2e641b090d8a86ae06b301c201bbce68e0cd89b830cdd07e17c4b3e060b730fbf7c3704864364036980db00dce06ff81c181c4e3dab0925057618f50ef6033ea3cb47ad10b6f42d312039efa3d57829b231990984052c053f2f82418ee9a9242ff044cc607c14d92026052631d5065d4dc8a60750cbc0bb7237505b9433c219e90cbc0661034d01a84238417060a6c847c427c211b40a464112098a08de37fb0a6e5ef6a1ff90cb83c1f0fd10a6e5ef421ff10cb83c1f1f9d0a6e5ef1a1f290cb83c1f0f7b053644ef8f7307ba2bc1f029b2f75d086a095702bb0d5a40eb2f5a27ba8857503acb80298ed015d80e90d9e21d9e07ea45770f66d7b8a14da0a6c8a6e432e03b3c0fd48aee1ecda255c0aecf692080285ba435801b100dd406ec037701c2877609c8242422120d5cbe3db1020aa10b40acc8baf156d040142dd2205c0842056645e38561967c8a6e98890b95c0f4884d25ed004d18358b50298f50ef602256f5a2089cf50e0800ae6b0b7330eb0a6d1c045e3584d282bb393585372f6090cb8057603ff03b3c0ff8111103e50f639eb5c1dd95e943f1a10be3d88021a83f1970e8212971c1040142dd22a78153e07ce5eb907cc829b2f19911ec3c6f02bb0f5dc7ae28e9604ef81e0d709a3c9e0a6c875504ef81f31709a3eda15dce15e7a84a2330888894f07a8822351eaa0c7a877b6040042dca1151112e044d1a950f55d0cbc0d3f030526d6517ee06a942e0a331c64180ce67a8b0400432e8337dea2c10010a6c8658029f0484d460c0d4e4354a1978198e0666067301151112e044d1d900816911abbf285ff09c788888f36d10be3cdd029b2f409144c0a77029e0f4100a28051602002100514dcbcdf593681ea11f6e8f7703d8ad35c70c2b6fe035883cf91b7e0e3602980f46d0b9a320c0a920e7ec082a8416040b2225c63d411520b72bd10432f019981a7e0454430521134112e0bf71a9505c18537216e50d343bb842e0aeba40bb40f2e4df7a293809e0062863250ecf59368eaf8242af3f90914e7966aec29ba0a6c8a6e5e78232bc0cb0053e1e7aa1f296aec3dde18ccb5691c79031dd6aced5d679c23cec593683dddc6ac29b979c63c9f1c7903f191e6e8f4757a5213c1d15c3ddd66601ef614dc8a3703f52ccc07e343efd66603f3a14dc85b946332f2f9144c0a37028c0f3210bd805ed063b01d8416ee07b44304234fd0d4086a152a50d46820021215798088ae04578116008b2048a73bb07ca1c9a8fc69e5da3ddd63b41f2a796c8fbf58ed0c74572623f3a79163c91796738d32391053645372e3c879240fb7479f23f19794684f007972f27d0a7c12135ab3a1aa1210267d614dcacf21718229fcd4c4f27033ea38d3722f065d4330233193740865e03308331c1a7e06a8034eb7a498ed3935829b214500a2c3a1f5c010e1d1c7041001090a88ae04578116008b2f00a080285ba430082a78153e05c402e30e6883e6435390d50865e0330819e00cc0ec8e0a6c8c664291012e014fc9935332b06a84330b16b829b21d9013be057678d10400422aae36422a41f85709a1ffa0800853645372319978248a261e22a18e80ec8077444ef8255c086a07fe428c828d80f6c87ac5cc40f13872688816467b24831d8ec19750cc09706432f0198408da066c03388e7f0822444440aec053642dca3199786c85ec02f681d841dcc86085dfe0255c1a7e913d779504004242a14d914dc8c665e1021478147c075103b62255c0f948519051b01eb90f4a84351ca50e620102c88de026299f69e0abc1d9a80a2bb9e0bcf0680eecb7f71dbf053644abbc169a80abb3572fc10d5de243a580eaa253c73cb04004242aeec90aea3bf0442f8f005115c08af022c0116409140e9603aa81d840ec8090f61b53bfc1dff210d43b64efd1086a1dd20a6c85b94633217b00bda0ee644ef8e770895c14d913be3bd833eb3bd82257053644ef094f077d6223777bf053642dca31990bd805ed07732182112ae0d3f432f01974145eef2a77b895fa77b53a3439913bd077b538eb23910edf45770770832ea1981198c9b91432f01984198e0d3f3735053644ab8ef2d15dc0f77778907bd778906a146a321984198e066e0334bbb78242aebe10cbc0cdf06a70484c77708d4648cb8331c122e86692b6f38e20c1508ff5dd0048082002e528338665e675c03bae76e9070a071b2fd88242a14d918cc851d028f028f80ea207b903e183e380ed889df04ab8ee703e54100108aa8454441791a887bba14d9145e04351d1981c281c6c1c82572f818c90c4006121dc42d8880c54062803d2ad4181efc8461742f05ba43d72ba20742c8f7f446f0c5640c520f7e42e62b9c40c341e96080285ba4315031580b988baf02b2210a42b0c14d976d8875503b081d900e9089df0517b9e59daba57e81dbc3b5e0eed0dce0383042d516de848645372319d64e490db432a9a75829b23b7d0a280516076ba3b597434d88a0a6c85b946332ecd10c18060e03ec01dd113be0957021a81fa10ffc87e142002bb3470c2ae5f0358838d80c6485761d7c219780cba3b36040b2454c731007ac461b01fb108c0c49e112e1105763b053642dca3199765485ec02f683b9913be3a1302bb0608829b2ec881dbc09df076fa1dd90aecd9e21a6ee902086a111176270485448ba15d881fc1001090a8480447fa1094109c397c4268a249c761e19ea0a6c89571cdb015d9ad9c1984199e114a0cd88cde432f019880cbae5320802840e020801f3970c286b1035c81bb810deeb92090a85364633229bc0a5a052e1d7509178200212150ccc066c022aa1151090088ff4493820bc084a093f2107061a030c315b907c8c77869fa35190cbc0cc70334b5168200a16e9153c0a9f26670401429b229b90b748414025a012d4096c096e074b03bf80f1c079102068207c171c076a44ef8255c2bf43a461d5b215040a8604350793a29b9736c3abf5d2b0e97c0ef284f01ddf0ef65d5c01de57418845c03c2ae5344ff41380748e64a2736c0a6e4633a180474ec04350793aea7d6a3e3a561d3081de50ef8853002a521b950d5c0dae036f01c4809d08a1f43288600877b2ea0914ae3a9903bca15d9b7f4121514dc8a6602980299c329a877c593922498624606b10ba8a245d0dba04c50236827fd24629706061b01170747639961e1d0486453721529234a19f24373227fd2462848c06af830d80d7c11aa14dc8a7f1d2583bd9086a351f05372e97c1dde8528086da1ac41b7e3a6103be2287911ae08ff4b83033792206ade66246394a740104b8026926b0532780678445f8197872ea065d645f0400421a8e83173b216950230822fc08bc08ff5cfb0e5f040b429b9149c0eef421a815d9ab3c21bd0d7286b11c308785834d019e8622016e609a284d242628131924941a691a6e865e0330819b00cf00671727d062969e506b11c3087bd869fa1a850cbc0661034d019e8b13429b90d6086b119392436d14ce69f60cbc0661032e81a680cf42e572c4d07b143d4240410d6238611f6f06b11c308770821484159a7d84f8847fac8fc2854e838269434fd0d42865e033081975cdacc96c268c1308268ce639cc84d39c2a5429b91ffe0519051b03d9d0f54b1231ca5044c86a3e3112467b2198819bcc8be08bc12020802884f021405128537228dc241412150cba8cbe432f032fc0cd40678066b8134509a4908002610131011cea492048708c69ced85b8820021215115c08af022c011640ec407650487b05d99190608838224530382ce6edceb429b90a60287e090a853642dca44592d2a0661033881a240d421132047fa120108dc3210448ba1975198c8494032f0331c14fc8678034e8134509a484c402709ac6829b2e6190a7404aa18a216359cd90536866f819b80cf4e4fa0a7c121346a721aa10cbc06610336019e00cc0c97a1a7e86a1432f0198419be066e727b2e5f670505e90ac90401424321168116e0ece075ba2d1c0b340aa602c2a452085ac12010cd88cde432f019880cbae5fa2d2a163222a9069a469ba19780cc2066c03389154845f825d8d60c1001090a9695047fa120108dc041a022eb52b9754233d988941001090a884e023601345122e95b80cf1040042dca19b119bc865e0331019740d340cf6040b2134909a284ba5cd1065d4330219780cc2066c0338b93d8200212150a6c853e0909a35390d5086a9432f01984198e066c0330033980900b94f11ff04864633a2cbcd5e41180117c44ea71601b7619ecade6728014da0b72865d466321978198e0678034e8134909a2897736a70522025c04fa8899325e88992e7282432319d0d900706082422cfc0b4016d671e4e38209a284c54c0b34a1698739031c95a1fd070c0aecd172f87fe9c928e4910ebc386057668b97c767c39fd901ce47d1fcc386057668b97c3fe4121918ceb916459f816e10e0c86b11a8107f688e4355a9c302bb345cbe390e5c79214d9145e38b20eed05365c85a28bdc70414d914dc8f475c70213c0086a09571ab38f37829b229b918ce8bd7032081d000ec40ff71c770e3c80f4484f003cd21ff56fee843504abb56788880423c70a03540345d053645178dfdc3fec337d0ce28ce6432f01984198e0d3f069b81aa4dad41a681a9c6d6671ba99f543fe366683bb23c9c1f2c0ffe71af04180213081683fe8e3203f54e34c2390d6ce19be86714673219780cc20cc7033c034fc0cc00d370354b8b59c562337d0ce28ce6432f01984198e0678069f819801a6e06a91c590e2e50ff8586a0b728c665c5aa17b0bf54484c0c14b8af182d07f61c4da1ac5c30c16e53278999a380911c803fe01fd81e8eb8615a6b8e1810d6205e5036201bb80e14389b1ab38d5a46aea121371330a260f4aad98822aa1151088204491c4803cdd71228a266b673889090735165ac60d5506a96865e0dd0234fdbd2429b909e031d142a101510200e871d438f238fd0d5c0d5f06b301b501b5e0da70894016e934301a1c02e6217504dfc1ff00eec8fb603fb03a3c0ed00f2703fe83e581ffc07ea45770d35c5e9438605c2801794211e11c86dfd0e3e70a335015a6b8401d0e3a8e3e435701ac40dda070a670505654376a1bb90d5c06b1038e8401d984467d5198c99ed2127048645372319d0cb835f41c0121470147e052003990399c1d4e0eff03dd03dd80f8a07c603e401f240f7c876d45770257c146e354602a5229b9704299f5432ea1981198c865e03308331c1a7e06a8034e8484c2c341084060b21e716f48e0460a6c8a6e5b01229dc0a7838104333219a50cbc0cc7034d035182c3411101b7701e7109e01e5214dc8455422a2da300f3884f003ca2d4596aa8358c032f058681a7e37a4182d0a6e42dd2dfdd0b940b9603a303b380fd2877545770257dae1414d914dcb7ba457701fa00f9a077043ad01e140e7407ce07e783f380e7207bd04af828dc6fa8885f17a522b1c0d5a86b046b3a73210d5c06b1035a0d8090e320e3e070b814500c64ae4e0f653667029b2d80914ee053c028b014500f5287b2480821ac40d90327443140da0814dc8455422a2da30089a0897079fad4800a6030fa0d518f2f8537216e918ceb73842e40172417ae0bdf02f8017c40be4074003a103b1c0f8807d407fb83f3d1dce895f051b8d99dbd1cd9e4633412190a6c8a6e5bb08de115e9486ad46af21ac10d5c0d5f03588d8090e080daf0364029dc0b708455422a22d380892368c024921e89093a0a660275213c0112e35200f3505365bbf83d5d6ef605166b6f377b022a2dde4089c1e8a0a6c8a776c0504490243214d914dcb602428a029dc0f6a84554808214c0088206b1036401b601bce0897027522b7909e00b4e03cd21249093ad4820ccc8669432f0331c19be069a06a703518239012131adba58680a6c8a6e488801e896ddc079a4278014500a2c374543daa3d5d086c0a4e1ac326be1879410050a6c8a6e428a014580f6a8f574298029386b0c854a4447841f4372c10050a6c8a6e42dd2db59152c0a9e054f81540172e0735073703ab80f7207d503ec01f391dbc895f051b8cc216b2e06b10377015950ac8885f02f28d80914ee053c028a014580f608f4f5b7f01e7963d40a6e422aa11510882044908648dbf16e0e04d44527013c0d4c41b491b4e86ae06b301bc80e0806c9071f8c6402b6c44406d18115214dc85301b76a19990cd2865e066381a681a8c060a42fd013a909e007965ac8363585372319908aa84544220843246dbc84f003cb2d4596b183554032f034fc6cf2305a14dc9a984275229380bf40796430524555a8b414d914dcb6b742a30257c0ed8074903b701da81dcc0774039401ca420908d8e436421b290d5c06b1035a01c640e1435024e4121c805cbe085f03192d8095c9c05141daf0401429b229b90b74b5d11b3c212d4096c096e072b01cb01dfc078103c701e44103e078543b52cc216b2e0a37035881b741b7e36671b01229dc0a780514028b01df11decb682022a211246d18077942980273d6d0c0a1e42a1811d4b5fc1215208408961a9505868211ed4ea14dc853004e7ad9ec50f419990cd2865e066381a681a9c0d466beb0543024092319ac811a98200a121914dcb61b421d021f810fe0e66039b01ce90e820745040f01ca5146e19941b2da67d50cba86604663219780cc20cc7069f81aa00d3a161a0dac9b91829b229b918ceb602453b814500a2c0730472fad8890d6206d80383038f8216a8b6f42d302d5c0c86864d05af81954194e3630072f213a925bc04f01b15a1cb50bca3635022aa11510886044402268225c841c31990ccc95c2432f017d4d47c113822dc845442b42c8c0333416e923ae87194357037580e10056102e622a9c2b2416e90e140e360e412b97c0c54164b0c650a6e5abba14d90b74b308576681ac45cbe0e361a80ad44810be333003b603b980ee807281b01228980a2805160e41218c91daeb3191dad05365af1214f823908cdf4338a33990cbc06610663834fc1a6e06a90b0d1b5a8243229b918ce8b3f02d001cf41d7c078a03e883f9c0fea07e543b8a2bb8146e05b543822d510383429b96bbc895f039435b79ae88d6dd08740e56039901cd40e8007441901a1ce50e50b33002f2b5018200a121914dc8826041381168116c091e076383b380eb487494577028dc33b0120a146e1b42438ca38d90d5c06b1035681c185e9405b845a71b40829b2d5ed0cb0d6ce6ad2d51e080085b95ab38d5a46a8e0455422a2d5d4089a08971a95058686b3c8bf70daca1705303a06a1440b219840cf446fa0800860a4dc881a85102c8661020c118086d7236bd0d5c0d5f03820363c0e3cc6460b72860a460b22fd8b0dc1aa10d52866106638198019ccd52e14dc8a4e026f21b510daa86ae06af81ab41b1c06c317a534c49ab38d5a46a8e35756a990770451bb26d86a72353d0d50865e065f819840cea06780677819801a6e161a64bf066658e8319b9aad2484d1a9c86a84354a19780cc20cc703330198019cc04555aa5845498cd8115508a8b5540b0d0c5a58c6434dd0d3a86610663819c4198cd52e16de9adf139f12136a7104004242a1110088667126a8011520dca8dce435701ac40d5a2f4a6a0504854821022586a54161a0b1904631207e245e0800848558cd8115508a8844d044b8d4a82c342306040b240fc0830193c122f04004242a34dd0d3a86610663819c4198c0917481f881682219934834d234dd0d3a865e03308331c0cd806710663322f822aa1151088804433391078103dd01f501f5e07cd43b72ccc1a80c100169ec16e61e4c07da2c351f610eed05ba4633a1864185e53020ddcbb6615dc2ecd19842d35c0d6206ee670534e309010c674319218c5185e474e152e054c02a6815399bd41ab50d608d674ed6a1ab80d6206b4038c838f81c2ec59a117e11f214dc8c67465b01964321c697c336c10012c34b19b034d21a7508a8865e0663819b0198c11a808f906b048c4a1ac40d900e3e184b10b58537219706610aecd035881ac00d7206ee0386038d866e2b27c1a31079d9a4d0a6e8242a14d918ccb2771a57ac42d0bfa060a469fa1a891a8c865e03310331c1a3c068a0334815c908aa8c9f314704854633231dd1a9c86a9432f0331c0ccc0d3f067301155182c8917422210a49a4c83d7d693a2eb10fb50a6e59bd214643ed4146987e4c9f00f3ab4621a4901db9666031da0fb5347f07a72d214182c8d3f435021a850cbc0cbf03308cd080cec067a23370a6e42fa81e5509e007da451b3332829b2149018ccb46e060b22f980c8c06450df383e7908c20aff4348a32fc0cda0679034434658350a1a8962a486610331011780cdc067a0345011f109a2850620270485429b229b918cc8fff02f28ce0966f4af4a03b721f69146c051907a723d7d68648d3f435021a850d448d46432f032fc0cc2066206638337c1a3c0d4e0348819b80d2a068a03348cad064d48455448bacbf5125c0523022f02c3c14fc8594429702bfd184c31de090a8c6647ff8d04d0ccc8cce4667a19a10cbc0cbf03308198819be0d1e06a701a441a7c066e034a81a286568338919352245d18eeb2fd422f02c3c0b2885a206130aff8242a14d90b748c66422aa1151089a33bb048ba11100a46045e049701e5567ca33eb0304a17f418ee8d4e432f019b00cf0068406878c9a908f88a7e597ea14180a06099e427c225bc0c240c5e431481731154e0bef0bb305364852217d90a5c0d3e48830a7e863323ffc0c6833d10304a2f980c8a1be707cf22bfd0d208691432f032fc1a3c06980336815c964d48b2716bd060202b88cef90cbc0d2619e383e7967860f9f597eb23186130323d15feb2781aad05ba4df3a2a9817de28e30ac9066c034a01aa99ce414d918cc8cdf4338219c919cc865e065f81988198e06640336019f81a1e0690034a01a780d540d1f034c819f40d5209a719c4831dd0a48339643010ce70088a84b809b10fff022f042b108f884804613337b863323ffc0c12857245f3017d40c8a0b5e4df381115161e0f9e597e9b94829b231990c68052e02fe829f9356a1826080285ba4567a2b39154e0554181b05cc82380594829b229b9667a854102a18cdcd12aeccc60f9ab36e1f2f0401421ca205c21c42bb866602ecd198421db90d620e3619a88cd71242687da46a72b97c66081c824319219780c24cc5a669a85e503ed2cc103904863243090cc590cbc327c19a1180e83ed2b97c3904b31f0c6507da593e060396684865e0333019e01a7e04554269226b860b4337c19ee0d1e06a70269d952414d96662895703e6a3e5d15dc2ecd198421ac41c6c07da572fb3269996076e97a522bb80d6086b166110f9757a521ac10d6207cd457733088e412cc100c648612198f8c9f066301e760a6c85ba428a828b81ebe8f4e4315164b9978a19780cd80480422e0cc3c1f3e91b919468f9e82dd2c5640c520f9e42e6211840c343d3a0d900706071f0c64085ac38d839048632595c2cb150e3a8b4e556b040147cfa2c9c1f3cafd74553046e50d620564420e81ae4085221be090a853645372337c19ee0681068f034981a9c09a709098ca900f2ab2b4048ba249821b69a98435881484149c0e360e4123d390c648620022f01848658a04804336a19b9197e0661034281a440d1204f8457f029f913cc8f9e42818c56593cc12196570871d439021ab80d6807040365016e116de849245a3816c195b4c57c62c60f9e45938f9f8633a113464ee8ae64573a191016ae05ac02fd02dbd1f3e8704435701c740e4831ee0c870485429b2ca64122e844d193ba115115cc85260334212888c7414d918cc8444029281155199c8668465f8198819fc068a1757b27187ff819980cd80690069701155090088ff42be26e5008c2047005a323d391ebe8644030d14c49936211383514347a0b143e7e0cc21a4a089a04544a7932098e64073dd87e4c49086dc29f918ee8c9f51a7095f0bdd2fce822702ff8573c121514dc8a36028c828dc1e9c8f5f43b72120111fe845e2281325109a52e570268ac910269425d9754c1ab50d608d67435701ac40d680719071f0385d924c10010b72845556fe8ade461ec841805bb04bd972f873210c64b15f18b1b2298200223fd0900884e020d08168880866c829b229b9146e0a36028c81da50ef48ef744ef013410cf09aae0cf3113d1a7f04700b11065e0d1b08ff424021001090a845e045f913a8243229b90d900da6036c037381bfe070303830389c642eb21b024922998dbf4121914dc848c02942e0085372319d62388b6e431e0299c62762d5a08008485446f9137986e86de918322f9cdd04b3c9701c31991a3c0d4e063ba16b80bfa15d208008485429b23ffc101e0408021d021dc087809160727039580e640735039e01cf90e80074402018101813bcc78a14dc8b5f05338313c32b419990cd2865e066381a681a9c0d4636b51bde0a6d0a6e58e72217c086a0e6f43942257c0b3ac76663a429ba0e728aee18ea229b90cb83a3a14dc8e8e451bafc096792dff832f03538909c14d90b72b1a1429e014500a2c31b945bb042a50b7286664667a57090cbc066105cf02f9c19dc067a026826b444c7c16e518cc90a9433323339199e86694ae121978197e0661066381a681a9c0676033d035180b82860a45fb02edc18ee84d042fa84bd98ce2484d1a9c865e033310a98854a1999199e8669432f01984198e069a033d03518cd04c4e4d4c416e1612c2dbe14dc8519051b07a482dca170562ea0c164305217d4090a853642dca31990b828bf605db813450cf0867a432f019841a9c0689063ba14740a3c29fa08008d3f4350a19780cc2065d033d0134509a4898e2c0b067a08df111682fa012e8870418c562c618ca0c62b15f0c6505ba4633a313c0c52b92a0b748c67430c830bc0b988c4e0c8705ba4385038d80c62863243149035846fae468242a14d91a7e86a2432f0198819be0d1e0345044c8122e8a7e425101284573412150a6c869a469ba19780cc20d0f0338844c88cd414a02a5444b8b0d429b96262054a4243229b918ce852a049b91b88633a1b951b9e86ae035a01c741c1e064345a785b8845f8816857f21201350e1a46350a319e19be8671432f019840cf00660069bb112988a0a6e838ca1c710d5c06b40356836380d8c78aa61d48a66354705b9572b8134536a684004268a46f9754c1001090a85b942a6015340ea805fd0305234fd0cbc0cdf068f0245d0b5c15ca15dcbf0261ee12120cb81f6a14dc8f2f42780f3f8fc9848682002701133ea1a2f131f0a6e42980b6580a948483487f0dce862b1bef84ab847c82432319d0d900706071f0124923962dba610aaf4a430d017a00d5a86324357071982dcac3604f7414d913bcc35e0ba013e214dcb0c503a42c3443804309b61a1309a0a6d05b95864817050d34865e0336010d584cc57e817ee043508de860a829b2c2706136308c183fa14580a280ecf43a723a7d202086b1071f0c2c10bb43068432f0349860f28620062b1c0182dca319918ce85c1434d234dd0cbc06610348034fc0d50060a460b217f418ee86440ddb8190d1d6c862837691c0214dd05cd6129053c5f610536423ea29dc47f412195d84319e0a6ca53c182ea28bc0e908ecf58450bf00757c14d90a78c1fe0a6cb07f428a03a7d1d5e85ba57a52359d399086b4031517b4929e305d8200a121939ee1c824e643065824326fbd3b5a1db403588120d090886c80383076100eb8855c0dd4016211d3e8b57023a9e60869f8182937ba3abe0d620483424221b2008ca08ce0249211d020acbf341d6cb00d18110bf5d0d6206b0037701c2814dc85b9581aac1240b82869a432f019b0380605364e0007488537216e90b9a05cc4767a28d8146e074e43a4225dc1d5eb03b442f845f847f410053430ae5f02ab02b39157e10561d9eafdc02dca1d21604808fe4336233790cbc0662034d033d80b8284d242e6825dc212842ca10be2ed91d5f0a6e42dca253c12be0546082421d2135ba86c84336210d40d62065e0d60a1a680b8285cd04bb81d391d9e8c3621650a6e42dca17685fe4894f04af81518209087484d6ea1b210cd88cde421a81ac40cbc06620767a6fbd0d0c0d26067b018805f9004d143ae217782c5416e95fae86b1037701c281c6c05cc57eda3abd14dc85550767a18645cbe0519062f22b3d1d3e8620042f813182e1a6ff65f9c3abe1d5e8ecf430c8b97c3194121918ce86c80383038f8216a8b6f42d2016957604bd297e04bdc45f222fb257e1abecd7e34188018ac6ffe1d5eaf4a4bdd0ecf97d983abd1d9e84864cec066505db284844241a1ac40d900706085aa2dbd093204a509251c0314dd0748421aafad829b214f85ed0484e0b7288fe4336219b50cdc8cde432f032fc0cc20662034d035380d220d2f069f01a900d420cf602e0a484c09a284d245db8303d376e1ac202bf26b7030ac29b90b72894f04af81518209087484d6ea1b210cd8866d466f210d40d62065e065f819881a4c069a0348833d80b82ae5e0268a17680bba0e9f42ef03b3d0b141bef462b075c8537217345e6a075c57b52257c5d76bbbe35602f495ecd0d4e48a29add8767abd7110be0eaf575da29b90b748a370dfdaa0b5471c29b95dee08fe03a4228dc5d7e8691465f819e409a4897703a723abd33b02f4a02422120d08c883be5e1610060b7485510757a1d655d9a05cc42af0bcfc0ac88bcf1d9f04864376a1bb90d5c06b106c701c18216a8b6f45a711b58537216e50b74aee517778bc550ba20b9f026923abd0eb28679467b2bb34197e066202e621a140d220cde027c815f911fc074e42d081d211d9e851a085aa49a50d620c4e3905040145372bbdc11fc07484767a28dc5e128eaf4bdd010d810dc105614dc8a37175fa1a45197e06790269225dc0e9c8eaf4cec066500908aed7423201ac43680070a5ccf05b94336a3379197e06620348833d8228c2bfa14dc85b944a78257c0e909add4d60a19b50ba205d04a650a6e442f8bb8512bebaee14dc8eaf4767abb405d768a37176ba1ac40e140e365ccf0706085aa2dbd0b420b57175d2bb343acc29b933288a375d7704864633a1c210e1486ae035881c100d900e3e085aa2dbd169c05a6085b049282bea2bf90b420612219904350e9105ba42e62b97c34308ace42a882adc0afaa49c0b110a6e428cae6782fa84da82dca1318099805c1461384fa8262881682002197419dc0d4e040b2484c08c004804d60a19b50cdc8cde4b4a832fc0cc206620348834f80d420cf60268a1180080085b94201046f8106e04b904c7a2edc181e9ba30bed04004242a16e518cc851e051f01cc40f5c8470047fa19b119bc865e0331019740d0c069a067b01429374e8624026296218906961e82002118409009ac14336225d888c425d812ee081644c705c182dd2b97c39048632456722b3d178e0baf0b99164d0b7505b94d60a1345098c05c142e80174457f4100108640434102d0400434ea59cd198e0432021a16f882dd2319d0c54062802e6230b8321c1fb1164e1fc208c0205a0a6c8957089588ff829b26e100a6c85b942f302f380eec8ecf03e501ff01e4c0e8e03f6a1fc512ae043502e0a2c9cb39c121914dc9b40086da1ac40d600d7e036201c60090884834da90b809080284864633a86015c1e84760d1b011d4094a08d645b7a10780e0a8d5f03708b8410c78064a1296062d8d960a5682432319d09248d8e46c7a1ab81abe0704038102dbd163c065216cd2dff1f8d054a4d159a9c967d054a876781ff96fcc1001380899f5026297ee8200a121914dca129086da1ac40d6006c1036201ba80dd806ee0385012110906adcb16d3ab68820340415423a010b40854049242b2a363d0d9290f646af8359814fe0daf06d3844a022220f2602bb01f280ff80e8e03ed0b6601ede8f4756e0213096c941005090c88ce0d9e810550924842d06c7215950d5c058335b104014243229b95b4eada2080d010551ede84740216810a80924856546c7a1b2521ec8d5f06b3029fc1b5e0da7089403d1d17fc04c239552da20200a16e9082a842d55950401440b810843430056542b0a11d808f01d844d5a1a08829b214507b7c121914dc847502981144829b219602426a30606a72451ce024121914dc8c6756bc2b46459ea049246c72363d0d9486ae06af81ad00dca0704038101c800a948a67167d1a328243216e918ce860116a9a12940948094716aeab47416dc87044382a1ab81abe06ad0369036b80e2406e10d1b01350139e8a56427522f180c78180214dc85ba4633a18040a94a13f4372a18f00d5c06d235c904014243229b90b748c674300812491b1c8d8f436421b250d9486ae06af81ac41acc06b4035e81b341b6e06e5037f01c101aee06c006d781b900e040e2606db0369c0e4004d41691815290a600a67167d011e90c868b6e440b810a843b48649087d218010b8425fe14dc8c67453f8b3cc565c920816dd2d005679a68d9202a1bfa18ce88cf1688a6cf55a1086b1064b81b8852b4121909248d8e46c7a1ab81abe06e0038201c09682c1219094a1ba5367b0c674467829590c7805a4296b0c67464b8b3cd14ac8700435a0dc68ead0c67853306df80a94acf316dd213f42d2214f8e730c678242a12190a6c8c6642460249856e48caf032c014e414ec053c029e814f80aec2bae566683b3c0f9407fe03fe03c981d1c07da063ba35390d5086a9432f01984198e0666033003398122e844d0cfa845495d7ab04058420fbf163c0b2101f2e078203f081215090c85b942dd231990f508f770737831dd1a9c86a84354a19780cc20cc7033c01a100cc00682069b83398122eaca443090b184090888c70232812600fb8a4260613ac968243216e50b74ac9403eeaa71855302c3f422e0231c093004fa5213025dc0b9885da0b83040042d60b231591a0816420d020b8269411c5642c100109f084fa44f3225d808e40816444f2c48820021024081407640819a1d391a9c86a8432f019840d080d3758df0464024221b090d88ac61435701ac40e3a06f558ab048642dca16e935729aca4309017400b8285da02e62b184090888c7024c2426836121b0d0d8886c643570357c0d6206b4038e81c880e0c071c58a30a6e4633a293c0c30b0aa0b748c675296018c10b98abe4084409d1835ae190e090a8c66463ba353d0d528cbf0663819d019cc6e1a14dc8c67424221b090d8686c4436321ab81abe06b1035a01ab41b2e0722037a81c180e381a7402a52b0a5169e25d70c8704014633a2db93ca2865512e48a9bc37e89a86090c8a6e4633a1c210e12a82d03570357c0d8406e5038201c083abc12120ec2074e4d6526a2c819c2bb857fa87084384a1c291c2e86ae06af81ac40d6806c2037281bf80e08070203640359c09089d8009070a6e55eb21b090d8686c44362a1b1939ee86ae06af81ac41acc06b4038081c741b2e06e906e701c181bbc071c15f201529573888c757bd048645372319d126e052a08e98b6e82432319d0932049805b7279450ca428343d8b048642dd21211090688c7024c811940930242602e622f3c578886ae037401bb40e320ab6112886318200a319d0d5a0d8e038087610082a842c02168aed816dc8b66465381949150c1c150e0c8d5f035881ba40ddc0ab60acd21744beb0fff07f701fe00e7c0ebf078b01f040fa407fa4909a35390d50865e0330819e00cc00d3715c62b7a8200a29b90b748c67453f832980c86a25a02e6294b1178e0bcf0617819240acca25b09390a6e42320293c090886c24361a1b110d8c86ae06af81ac40d6806da038e81b701b9c071c1127054a83d5216e54c0a9c044cfa8263809a489770b83048645372319d56028a7f024c024dc149e052a024d087c4090886c24361a1b110d8a86c643570357c0d620d66035a01ab41ade0d7606d701b680dbc0ddf06f701c200e3a0d970374837980df40715037a81c181bbc071c04f38190d568aacc215dc1fa218ceab3e50ba22db915dc06520e7b87ea87ff815a40ff485ba4300873dd189c05cc4844017a00c648baf056f815e0567cacb534e876d636ee10061ffe0af607df2319d42e88b6e42ba81948194e2b2107e326c2c2dd410050b74860114e4218c53b6885e002f08176809d00a1f0577a444408a21b45020aa108c10bc88d707cb839bc56140f7f56130f77561107dd43f0814d90f040fbf075781ec550141ea24bf2a88d15598a71d1f8c853643e501ff81e4c07da02bb0277c090c8a6e557521264090886c2436221ab80d62071d06e72ae29094829b9430e05b842a521c110d5c071d55c3054a4200a1219556804844241a231c08c80499046b83b3c0ff82abd12652108c085a0e8e029b216e91ede87f143d6a289c558e1faa159c856545d38ab68577042d50d6206ee038502b390aca8ba702e6217693f5c29b918ce901a429901ac40c86870303831ec583571ad89094a1ac853723ffc161e282d14e30a9b511de2a93154c015290ff4aa9d4463812110d868d5f06cb8aa2c18ceaa87553783298321c319d518829974321a2d3d4ddc3739518486b1046381b1024241bd10dea86ae035881ab41b1c06c40ec2048490949a6e8633231dd22b26a3a18ceaa7c431e0a311118e0484436221ac43b6a9e5145a70fb78633a3ffc0c86a9974463812110d8686c446af81ac41b2e06f507df286b1169e4ebe14dc8c6743008120d0d8486c3436221b150d5c0d5f0358835980d5a0d6f06bb0367c0da40dae036d01b781b8e0dee06fb81c481c5c0d97036701b700dd206fa038a81c881b9c06f50383037780a948a5714e3a86b10aea2a0d151d8190d532e8b4f046381271111c2a3515df0c67431e019543ca2859042d2857a8200a16e918ce864354cba2d3c102e08c7022801271107e0446041f01350543605915465015990af485cc458721784177c061d02748279d196c16e90c02055e02e6218005420053544cb0144513ce861c0a030a6e42980265c274c10050b748c67430081880194c0643432202d3c16dc8b5702c60163453f088c7024e22238107e0aef42b32a328d4641005082aa9c106332a7201eee0fbf03f08a77108c829e6061f0193117cc111114eea305935aa34fe0a6c8a6e42dd217080c588530079f213b417fc21f418cd0a6e42dd21271522029d242e1018b10a60050e0228885e82dd218040b988c57027a025fc13fc0aef461f02b5832641194db3c3ffc3fd41c7538fe86ae047781b08241c2d3c534a29bb0241a1b0d35b2a6e2080288ef058f252b8200a16e90d8486c34362a86b10d5c0d5f06b302bb80d5a06e906ef01055157c28ca02e622ad8177e159a1ffe0af702328165509089a0a434aa1b0d0aea066106af8365c0938844152b104014633a3ffc51f20483436121b0d0d8886c543570357c0d620d660356835bc0da40dae036d01b781b8e0ddf06fb81c040e1a0712038e8365c0db806e906f301be80e2a0722037a81c181c3e04154321a191052a8296345a78a4f1157c2843457b811940b2a849c434aa11040cc2a5861ffe07f8528905364633286b10aea2944431d01d0c0ec809df46130ecf03e503a3822328c260b728c6647ff817b00bda0fee50d62a4f10aea0abe06072a10d0d428af7033081a542cac3ffc527e87c150d6294e949e43ffc521c0fbe42dd21804169e21ac45b72a4bc093884651421a15800b98912d14628aef8200a12190b74860104978a44009a8291a1421a158010ae042e02e62180009d205354f6e2279d0c38064c45d705018db3a2c5c52241b74430e82c390c988ad70ab3112d061b8b0e830081120577c3ffc157c284342c922bdc08ca05a902caa12710d288695432f019841a9c06a10633231dd222205b24d7c215d4d3041005090c8c6747ff823bc082a9c7f0356a1ac138b80643435701ac40d8406ed038201c500e42048442320126451c41fea0abc17321ffe0b6e485aa16380aea0fc65465030f835ae911105f3030590d428661034a85968200216e518cc854c02a681ee01f4e0fae0d69857282dd244b40acc8ba602e91ad785f715bc8633a329945fc10050dca90201b9d040145372319d51500483436121b110d5c06b10356837b81bee0dce0383010550a94865502c8216490af48abe0edaa16945b741005090c8fff0477810550d5a9c5c03570a2650d84070402c70121109320b6e0ff5040145372319d508686ae036101b940906854a44778195450d8105608028a6e42dd2319d1ffe26e407f701fe00e7c0ebf078b01f040fa41111138e09cf45048a82d142e8a1950c780c4f0318a18c1174c05cc5034017800a94865514360105511de6eb21abc86b24e2e0357c1acc06fc037c13b082dd2982d506828300318a18c1174c28560b990401438ca1c710d5c06b4035681b1880e412190b748c6747ff894b10c62a597032401780508686ae036101ba00de40484541e01568125e05700fcd04014356837b81bee041542bd023bc2c8c10050c0204834477810550d5a86ae037a057982dd218a445be27bb0b9904014e7b8732080e41c210e148e17435701ac40d6806c203640359cf15410050a6c8fff03f729e8c4c16864413f52176850128719438e21ab80d6806ad036301055090884834211823b808c808d707b3a1ea90aec0a274fd70401429b216e91ffe252c430c01ea91f7c8bcf0318a18a8178e0f67451389fc10d8486c54357035980d5a0dde020aa2b3908460575460b0483446b893290846057612b723008200a12190a6c85ba4633a3ffc4f7227bb02e621c210e128e1743570357c0d6806c2036681b501c5e0d6702422120d082a845c0232024bc084608ee03d5218b41ece8a270318218480c9004c004df81e6109700522027d21a110d0a865e065f819740cf29816185c241e0c61040142dd23ffc0e32871a471ba8b7c0d5c0d5f06b3076d03b5a07080391037780906841542e6244b4085a0c2e1161064c8200a12190a6c8a6e42dd2319d1ffe063c13b521c650e348e36471ba1c710d5c0d5f0358835980d6806ad036901c200daa0dce06ef01b18082a854a42422120d0846042c0216823b8194c0a67032a01190125e0f6743d0213540f54857608c62289c211e0fbe48e408a840b9885e802b321760136e08670be3079893a00100514dc85ba4633a3ffc4e8c04844241a119008ca0fbe53a8a17a00c6286324653018a0175e054a526523739085a06b1037705668537216e918ce85cc438421ab80dca071402a5230fc194c18c214dc8c674362276d10d620ca6219b0fff062708ca8318c1005090c8a6e424c812110d8486c4436321ab80d6206b40356837dc0e100e2e038e837380e38041542a529bbd18ce8fff047789c8c447c190e0b748c674653019543b68863142f005928537216e918ce88c7024221b090d8686c4436321ab81abe06b1035a037b81bee0708071701c740d6c0d9706e701c700a94a6f3537a012714df086490321a32980caa1db44318a1780163e85810af505ba4319294b04dca17321ffe9bc21ffe26ef024e222383f34319d1ffe22490633a3ffc0c8686490318294b044de18b60ba848b60b748c6752faa15d44d9888c7024221b090d8686c4436321ab81abe06b1035a01c040e10071d06cb81c880dea0706038e0975d2e6c29b918cea4261353218f0481e8c4e1034085c50a948464053381954090886c24361a1b110d8c86ae06af81ac40d6806d2036d01c740d9c06d5036e01c400e2a07060f28a1c7009aa224745a7088b8220087a24c16864405a7814d913bc9a760b748483524706fa4361490e50800848542dca319918ce85da124729660423c08d712962965c0c9006181337899a10a98054e039a01d500f700fa707d703e5d1f3e8bcf0318a18804ce8865e069f818290bfa0c7746a7a1aa5197e0cc7069383399338c121519be0d26048ba16b058b410050c5208ef0318a1055179e26254c4904014242a14d90b728c665325a1834183c063a03a181d900fc287ac43f822f3c0a2c26180318a10550c54042303db295b84aea865e066f81a18122e852d0a15253c1323888d44c5c98e208028536473f847091eac8d3f4350a14580cbc0661130c019740cf404154211a605839c81005460c26180cfa81055084608ee127288c003d4c10050a6c8aee1312839bc1f7e07a8420aa145918549858243410050c020aef437a21bd90d5c0d66035681c041c1c04154da18b6e8356a81b86af41ab50d6086ae035881b080dd006f20378012110ab4092f2b790c674321a949d1c7ca4e24358901a8200267d4102c897609a5048546332245d147c07b803e181e95492427ba0a6ca24551e6a27792f7c29b9430e23ff42a52231c4358121214dca5c04463812110d8486c3436221b190d5c0d5f035881ad00e020708038e8365c0e440dce037a81c180e38054a50d62973d18ce863c1207a31383ca29cf705a701804577c16e918ce864345a7897244b8e1732185c10880c991ec54314873dc9d7c16e90c54063142f085118243229b918cea3ff42ba890984b3a863c1207a313840d0217142a5211900a640a67024221b090d8686c443570357c0d6206d2036d01b380daa06dc03880794509aa04f4049b02d38447a5d1a487285da12472235c4b2a8f1f48e70c2f061b252792c9239bd15dc1ce60b728c6652b2a2dfc0c1a060e031d01d90090a87e145e7884780c62862a03148938849ca07b643f8293290f58842312b7095d50cbc0cdf06930245d0b5816260a6c8666033c0134912ec1083425495b7829b2219c33ea9083465f212a40b58052d022696378633a957520348478035881c0c0e0c0e3e2b67053642dca319949c425274322094f516fc0c7603b082ddc238487b447ab234fd0d4086a146a32289c0cbc0cbf03308331c0cba0cdf033b019e80cd211c80f35a67d4098a5ffa4a769bf01d5f22354a730aee0f7b04015294294c10c5208ef020aa73207cbc32fc0d222bfa49340484422e01195256442b82dd4105516dc90970d5b24e54a430c67514e2190d08ca071d4dd484848200a121918cea506421181055499486ad4358271700c5206ae035888a71399006c2037401bc80e3206f005a7812110ab406304497819202b783ede0802a4d54477810550d5a86ae038c81005090c8c674314823bc0c62863050b8a1055179e06490617819200d5a86b0435701ac40d8406e8037901bc00908855a02b4824bc15be3ede0a6c8514028b07a48633a1190090886c24361a1ab81abe06da038e81b7009e80643430c0500926901f7515dc1f92499e07b1457707b2924d0121108c824c7118287a88200a1055229c11ea0b728c6645e7884780c628620125ba19781a7e24ba460b21829173c6e2e0cf004d2518319f58242a14d918cc8cdf06a70355c122e8c774296816b40bfa1942080085b9454b815300a9c0f9e47cfa3e5d179e211e0318a18c90c40061202c522bf91a4c865e0d210c67436121b110d5c06b1038081c740e0c56ce080085b944bb825d8812c100518ce8483436121b110d8c86ae035881ad00d5a0dee06fb81c040e3a0706038e010550c868b4f05b722d990c5224754318230bc2bd418a40ac01646080085364537216e518cc8c674258812c812cc0967039501d280efa078c02020912c1deea441446b8120d0d8486c4435701ac40e3a0dce0321a15290c880a57028a0267d0cf0867a432f019840d0c0d4e035086290284c29b9203486b106d301b581b9c054a42980135435061de2090a8536428a0267d0cf0865e066f81a18e08416e90b98a292438421c250e148e1745a781ab81abe06b1035a01b080e08070203640359c0908a10f090705ba42e10903c45248c2e05a789078423c18c245be108803262524c0e4287224391a1ab81abe06b106c7038b80d861fca117084848243229b918ce863c1092232980ca4054a46e72373d0d6206b403620383c0908849916dd04014243229b90b748c674d7c0861c342a054a420aa86b00908848342320126408ca042a0477023bc216a85b8435881c110e0a8d9e038501c580e3006ae06af81b481b5c0dc7036a88f650b841bef4653062d82dd2319d0b9890b24260068b10c9009bf031e0135043b485e2434904014243214d914dc85ba47ff83fb80ff0073e075f83c580f8207d2088888e080a9486e54373237390d5c0d5f035881ab41b1c0dae038401c740e2a06c4037707f280908848347b3a231c08c8049902328235c082a87aa428b0108c085a239942ba83ef90fcc8565456722a9c179e17320a6c85ba4633a3ffc470e863c0d16217080b9a1bef50768194434bc07a04296041ac098419f545450c674321a191045e685da460b0a570200a12190a6c8fff114121170118e0464024c81194125e07aa519aa1c210e12870a470ba1ab81abe06b1035a01b080d9a06d4038a01c641b5e06e4071781b201b4c0d670241a10553b0804230215023b81ece8a2702bb016e918cea34f42e108d49194c6fae4538862d061722d38633a8d21194c062d514e217680c888c1618ce86304309030fd0c780648029b23ffc098009bf03cc213500a4404b810ed213e90bf406854814060a8633a15d84580863c032208bcd0bb4231946591edc0a6b0fff1194a2f3c7df410050a6c8fff0318a1c650e3886ae035a01ab40d8c04154241a108c11dc0f674513a3058200a14d91ffe062a031483d9d144e230a020aa1ab51abc86ae06af81b080d8087a608468c16090a8ccf0338a15291810c66863328c0133ea86604dc49b91820021215303a081644bb013493278067a448ba47200cc2044d0667845482dd21731185c22d3516f842200c9894930390a1c890e4686ae06af81ac41b1c0e2e03618406809069d840c5b0401438ca1c710d5c06b40356838b80d8c04154241a23bc11dc18b6080285ba47ff86fbd3b681dad031821ac409068415471ba1c8c085a0d660896819311bbc05d202b30fbe8200a14d914dc85ba4633a3ffc45388532032a0299c194c225007b3a1e8109068fbe45138235c399004154211810b0085a118c5150817310b9a20ed02610219c2e1a285e179e063142f221c650d5c1c360b748c674321a8a490e3a8e3e42e101ab80d620714345904014633a190d0e3a871e471f21ab81abe06b10361038bc0d60101a0df7a120d37e818b6090886c24361a1b150d8c86ae06af835980d680708038e8365c0dd2072206ef01c7018cea2501135864387df216e939eea25a2c3f0fff111f010050b74849c4edaa73dd44b405cc45e382efc159c863242b328960185e083f156d0c2e02f4063282dd215a815ac064c4617018b80b988bc70acd0c6747ffa2498633a3ffc448e86180321a329839ee3efa0a00920f09e90a6e510f012110d8886b106e7088c42a5416a83f3416e918ce8601026f226dd192c682e0fd08aee0fc307bd45770f7787dfa2bb87e743ffc0ff4a12a4359048642dd21804169e09361113a682c4dbc121914dc8c6745a7824d80c8684de453384d582d40b0e824323ffc118e0464024c824bc0ff48ecf03e501ff80ff80f26074701f680f5a8576029b2277843ea8536509501fa90b7090b5438221c150d6206ae06af840681bbe0de607b7a15a4144e0ade45f306e80182c99f504bb9182909521d68305283f0230634fe090c8a6e424c014a0090884d4436121ab8369411e8241c121914dc8c6745b7224dc093205a505a781529420e0c3f4321a25fc0a6467ae080288ee0216013a429ac121914dc848c0d7c0861c42e81a1502a5286b00908848344638126408ca05b8485aa1c110e0a86b103570357c0dd406ee03850377c1bcc05690200a16e50b748415421683f190aca8ace45d382ad90b988ade42ed02f983b0a170618ce86c24362240f10d5c06b1032a81c74d4241005090c85ba4633a1211090688c702320126408ca041542dc242d511dc0704435881ab80d820716071b06fbd1b1c0dae06e3818c542508bbe1087018f029ac12191b9c8dcf435881ad00d880e0f35f3040150ba0436d368006b106bf01b1042be8484507c0205c36a4235a090c8498049b9a0a8243285910d621e51424c81694090886c343632357c0d680715038e1ae0836201c581c6c0484502986308200a16e918ce86b0036201c581c6c1bef420aa12110c6085c203251e11848ba4720089a229e090c8a6e50a2a1ac40d8804834252012940a949a2116dd04864537237380e0c054a44a70b6e8243229b92180212e435881b10367a04834252015290dcc8dcf46af81ad01bfc0e0f05ab0b6e85372319d1b9c0e3e353d0fc6457707ea82dd284910c6085c2187f04864df7a76d00d620484424c9e51824321c651c6c871c435701ac40d6806ad06c701c040e0c06c602422120d09321d84296b040142422120d3b081df0507f010a8274c12190d8686c446af81ac40daa0706026f224d85b741005085811ea0c14865049080d3f82d10c8f82432121109fa0630438ca1ab80d5a0d8e0d1b04928200a82fc24341005090c8a6e42dca16e918cc8c6747ff8188038a21cd20fe622e3c0b920bdf02f9019040e8005c3031e818f81fde9d9b100881ed5396007fd463ba16780cb820681035282ad149e1bb4052701e690bea0c16469fa19780d3405c1431203f7d416a84760477812491b1c86c8435701ac40d8406b00b25041582432120d0d8486ae06c7037b81bee049242bd016c02c8412191eaea081435881b200e0c2096024928218090686c343632357c0d680715038e018c1187e8fcf45a3882082dc412150a6c8a6e4493014a00f3485f5060b234fd0d44865e03310337c0d1409174296a01282432129416de8fcf457707e08200a12190d6006c4038b038d80908848343182784409300c3f420aa6cf40b0808ef0249236391b1e86ae06af81c100e0452d614dca0520a950401424321b950dcc8dce43570357c0d6206ad06c701c540d880e3602422120d0c609e11020aa11d00924846402328c3f82dca295c406605c1434d234dd0cbc066103330343c1a7e0671060b217d40f34a04110090f57901d21ac40dac04de42208472033ea11560d880e360242218c108c804fe0d8204dc82dca2ed80bb805dd0312018291fbe8d3f4351219780cc40cdf034081a180d1a0d1e0345080481eae84f20dda08054090686c24357037b81bee057a02c822d5c8ec414d911ae05140a1111c8202704864537216e50a041fcd03fea19703b4c8bb602ee818291a7e865e066f833fc3fdc86b10364037383fe8054a452b814c40a60049243d12249809ca889f209b0a6e453f87f783fc68478023a9fe9836201c581c6c101a4f090484824321b200e0607060249224dca5ac120d0d8486ae036d01b788c54121914dc9010452781ac40d900492423a8120d0d8486c6435701ad00dbc071c0288227d8318416783fec7d713ec07f2209089f8c09070a6e47ff8766c3f8487f2432e07f6853723ffc3f7a8f17432e0f278243229b90b728c664fb287e2d0cb81007438ea38f90e4086ae035881ad00d8406b00365012110906845c0ec207e300fe28f6f4747072c00c480c7742e0a1a691a6e865e033081a101a1e0d3f0338830590c8a0c8e0fc881eb5346c0464092505364513813e10a0811c814fd1f71090d0fff039f01fe9090c8a6e4633a3ffc196c06590321a1c751c7c8720435701ac40d6806c2035801b28090884834ec201fb93ee0862407b3a761880d414d90b728c6642e0a76990d348d374e58019780cc21f1118ef0fff0fa3a29b90cb8059d1f8d0a6e47ff81fe50cb83ffa18ce8fff0fa5231fc0ff29f4b03f121fa515dc0ffe4da1238d9368086b105a701c182dc46d087ff416743f147d0d1ffe1f4503fd22cf87df416740b3c3f1a090c8c6747ff87cd9167e05a003c501fc916dc8706435881fd939041f7a080285ba463327b69096a096e072b0766c3e10077c4e58031dd0b729f1945db017740c148d3f435021a851a8c865e065f81984198e0cdf033b019e80cd279b20a6c85b94633217050d348d37432f019840cf00d0f069f819c4182c8c8e028a04720368c7012090a85364537216e518cc85020f6e211e00f109da645db017740c42060a463ba34fd0d448644032f0198819be0cff034507b88143e8a57053f814c02368926003bca24981dec84e5448ba1490127c051614fd06de46dfa1ab80d6206c20f3884848241a4710288c3ffc3cb207fa42dca31993d1205c1434d234dd0cbc066103420343c1a7e06710305217e80c9c0fc64f6187a44241c319d0c7856ca090c8c664f49276990a040e8e0e37a31dd161e064403f522bb83d4c1eb0024921290094a1ab3484b8b6f8242a14d9124c046402328245d0f5a87ed42548289ce34c121914dc8d8f4365243d91abe06b4053f81b001b5e0725039002ff839fa8f4742528697823d44040d0f411d411dc7606090886c24357036380e3a07240ed3214d91d1c77760b728bb602ee017740c148d3f435021a851a8c865e065f81984198e065d066f834780cec067a0334879b108008485443b810f4573c319d0d900dce071f0797c321c4720080085364e02267d40a2c0455426821151083019c8422204bd8b9e0b6e8243229b908ea05320249212602a54765818cc9d9b0ee32140839600c7743221e4a85372319d1b9c0706071f0152921822dba0800853642dca78ad1b1e86c843652357c0d6206b4039286fbd0e4005da02e0a1a691a6e865e0330819980cf006710737847203c5e0816428a1ca58200214d933ea05142fdb0e6f3c5104844ec204838edaa14d90b729de90f1107790242410050b749e0f0241a1b090d8686c64eda21ab81abe06b402e101ab40e2a071c020aa18c1119c0466187f1e0b42ed0771d3b5a7612090c8a6e42dca16e90b829c6f434d22c3c0cbc0d3f0305217e83be084a4025286acd0d5c06e5038201c500e32054a45b7218c50c6084fd02c21b098200a12190924847a446381b0135c210563bcc04844eee0483829b216e50d849db44357017680e3a072402e0a1450e6e41215090c853642dca11d011de04924493011903b8e05c1434d234dd0cbc06610687819c42390091742968404c3d4418903eec10053b4c85da0df7a1ac40d901dad0eda0121109069db9020aa23b83d8c1219118e0492423a87b187ff8fbe82dd21b090d8c86ae035a01c200e386fb20b7486ad46b3a1ab80d680719070b9bec82dca31990b82869a469b21978197e0d3f0353018290c9c189a0b728cc64dc8a331c176c581e1ffe1c824e6401ac40d900dce06ff81c0c0e0c0e3e0393073dc090884834ec001cf8ebac11d4e384472434d41005090c88ef38e51c70082b04014243229b918ce9cca4577073c8082a847404778757824941001080284864e8e875643ace0415420b0231c102c84924dc8a1290094a73f6090c8a6e4633a3ffc08e808ef0477012491ece8499024c02db90a94865516cd04004200a121914dc85b946332319d1ffe1cb0063ba19100c869d3e02e0a2ed80c481b91040b21058082a84740477812490fdc8499024c043285b741001080284854243214d914dc8c6747ff81a691a6e869d432f01984198e0d0f03388331823900816420b0105508e8049244930119009320498048ba15290a5a0655080982db83d541005090c8423020aa231c08cc0492423a811d8094804a502dca73f40c149b91069fa1a850cbc0661034d019e80b8285dd0e81a72c00c423d9a0a6c9cff03d221458e02414d90a2872ba18cc8c6742fd019380cac109518ef06c64e72a1ad0179e071c0c63048645372319d0908848344670231c092484a402528152916dc8c9716ad05ba436121b190d5c06b4038401c700b9885e80c63069a469ba19780cc20d0f069f819c4182c860a42fd1cc082dca35390d50865e0330834fc1a6e1a300c1504864cec1bf382dd21ab51ace86ae035a01c641c2e164d0c6304854243214d918cc8c67463ba47200c880c8e0321a29f914ae052d032b2245d0b6261360c46062238df05b94e52a2ed80bba060a4dc881a850cc2067a38090400429b216e518cc8c6742e0a1a691a6c8d37432f032fc0cc206660687834fc1a3e0671034701aa0182c860a48e4031dd191c05fa044b829f90c880568022a2295c0c868424032b22d5c573438d837de8bcf0c630401424321c751c7c8720435701ac40d6806c2035801b2809088483420aa11d8118e124a0b728c6642e0a71810d34864e351b0485429b2149020268c260282014b409f08462122f05b942e0a189522fe34da090c86ad435821ab80d6206c203640121109068465023b04928537216e518cc8a26051b814600a341c0f02e0a1a691a6c8d37434ea1978197e06610663819e00d080d3f068701a980ce206a80663030590c14864e0200214d918cc8fff074701fd80ffa0ffe03fd21eb51ede8625463ba2c3c0a48064503f523f19383e8a0f047306b484cfc2bb838388505380904004242a14d909f089ef422e010682372081643f6a131408c41ba40a1105b945db017740c148d3f4350a19780cc2065d033d03a3833ea1346146e3b3e0cb83b3e37f81d7212ae6b761d3e84c60dd7053682ae058a8200a665033b005654241a1211084208ef082b0484485aa126486dc2bb83acc16e90e140e3602e6218c5174c18c20b9886ae0e110b470553016e10e08870543570357c1bbe0de622830957114f05b94deb830591a7e865e034d176c82dca17f437a286a84330834dcbb64319918ee8759457706f08376e0eb645a386829216a86b1035801b100ddc1bbc090706904348a1978197e069a03501b598200a2a98119c0565421684158633219180c8a15fa186c08cf0318212110e3886b40d8d050c429c0a1682c92120d1bee86ae0d8506240b150536428a8508885b8b6e829689178633219140c8c16020cba8660432f019841a7e18c2182d06a8034e9b5988e401155372815cb088b048544970249c2c0419750cc0865e0330834fc0d506e1e0b828d37433081aa0d69c484c3054251848bc14d9145e1dda0cbc0661034d035380d426d6a090c85ba4300816c4094c1aa3026a1a9b8275213a110ac1142080285ba4300810550b9889e705eb06da80a6a84ca0a2304c9042f227382f2410050b74858642c2a2ebc36bc049c441f815a82acc29b918ce864a0527861e8305216e518cc85fd05fb831dd20601706098c1706090c9b3d0249236390d9486ae035a01c100e4005b845b7a6bc8633c283853f42d1c155c161611de2d9a0b749b3718cf0486438ca6cd486e410050d6006c40241a121108e840aa183e06100c610486471b21c710d6206b4038301b1816de84a5090704014243216e918ce90db4358835f80d8806d1038b038d8345a04834242211d0094a047504a38235916de8420038221c150d5c0d5f0369036b80e3a06d50321a137509aa9b080318218c5174c30fe18ce8c4e03288265c4eb4121914dc86d4436aa1ab81abe0d8e036181b9809249a1f09071021090904864497824d8090885b8485b86c482d2016100c8686520c61048548990120111fe88be048ba11b8358a87f007ef1213826a036b80e246a6e1abe357a187e18c2212e36ba08e0285e35801d22097017da0cc2067122650d5f0e4507040b710a6e42951aa8832f035380bfa31de12ec205a0a6c8c66467f8353818ee85fe052f84e4820021215115c045809f11600181f0485429b2127889dc3ffc5a34598426941001090a88ae0457847e85b7a16e10b605bee080084854457011604f7414882fb4425c6c74319d0e3a072435111a0042d81189832f032fc354e86850291811784f742d3c3264121519be06860cc3091785372319d1b9c0e3e0d43054a8321a14d02a544370372c13a9139e8bc60c0104864537243d809248a6608749a238633233fc1a9c696a1a9c31de1a9c91550c150bbf0b991a5b1a9d065e03330454832b0643865f866d82948643871f0472c85ac121514dc8a57053f8695c348a245e090c8a6e4356a1ac10d5c06b10372842d5126e152a090c8a6e4633a24dc0a54120316dd04014633a166034000415446381211341486c2481e22d3c0d5c0b5f24c30a4e0a9505fd0c150cbf0d0b04014216010a84eb41978342431dd0a6c85fe210b0536463321130095204e2467fa1a010cbc0cbf0332019981a7e0d4f0453a3059205a0c7742fa844586332337d19cc865e0663834fc0d520c16481682f9818ee85f5077721e110890137a080284834242211d08054190d0b482dba176c1706084c11522390115221100c3f2165048645372436d0d6206c40241a129409480b6f42a52383d0d68373e0948152a0a6c85160f5b05ba4567a68600ba417320b74856542f00acf824321ab50d6086ae035881b080e0806c8024225cf02dc42eb82fc4121121fc42d60802859d02422120d16de8421023d216382b2c121918ce86b048c4a1ac416be06c8071f042d52396124a2e1a14220800843104338816829b25afc13be19ce0bb599ea8b03161a8884961a827a09fe8200a121924b619de07dba3b7d2e8a04154b2525b390d848b4e21b904014be005ee80ee084154b2521b090d8886c6435701ac40d680708038e81c180e38594a0a6c88f604ab866ed0f2219bc0fc304004242a197419be15c3102d040043332333d0cbc0661032e819e8b6845f003f4466dc0ef807b14be007b2829b2145433628efe03dea5f007bbc666033148e56334506664667a19a50cbc0661066381a681a9c067a06a30484c086a66821cde97c00e7305b94b0d013492b84860a4268a2e78176e17061d2c07594be00eaf82970c778376a1bb91bbc86ae0358835980e10071d0383038dcb294660d096007824be00784829b211b40a5a14220a6c99084537814e40a58052e0296864c1086a18ec32ef0816444b84548242a319932b418eb0b9985c70133c84d1425d017982dee961a423801a691a6e865e0330819b01a8e06aa033881aa011fe847c448ba31dd164e049502fa909d8242a16e518cc84160221812e4329a8926048ba337d3278865e02f612098200a12190b74849246c721b210d5c06b1035e836dc0d600415425a025b8246289ff461b046a866fa19c50cbc0661033c034dc2c34134a0bea1362080088164841a59bc32ec6438325004350c90015d8324c84c5026318468200a62a82dd463ed0cbc065d066f81a68323e8781301d04854b0d013450cf48cf6433081988199e0cde022aa245d08008485481f8249c102c88de08f904014243229b90f1c07a14c50879982dca31993144843502610634431dc18fb432f033fc31e485ed05ef09c68200216e50ccc0678022aa267909a2841802e718f1834318dd833a819e0097a267a31d618ea43c097c883c717c28b86863750cbc06780268a18102c348d36469ba32fc0cc20680033e1027867b833fc0d0206a50b7f2269809e4047004e3214250bf805fe0c4b05364be1a1e040f1c18684b86812e4133c8678433d219780cc20cdf067381a04c60c1aa0909c35380d1204f20909829f9090a85364633214940a4c0917463ba11b40898050a464f09468333219a10cbc066206a701a28242629fa096804b604b7010340ef298671ddf11340c15049614fd0435312904f002a5246940dca86ae0356836380db404154249213d0097c046813fd040142dd26165096804b604b701e040f1c040d03bca619c1dde9868425c8110c30f2961a434d234dd0cbc06610333019f80cf8045544d38181426cc14d90b7284d2433c219e50cbc0cbf067b81a6819fc09a7026ca40250be8052502e0a1318ba8c5c70b884121914dc84f002a5246940dcc923144ffa357c186c06be036a811a9125e26de08028a6e4bf5861302f06980e0c2381055082c171043d0a13c03ccc249824941314098c17c20be4015d8c23460b053741001090a98334b0d21a691a6e869d432f01984198e06660336019c4198c0455440b220bc0884114008f904004200a29b9303a0816420b010550d5a86b046b3a1ab80d6206b4037281c100e320e3e070b815292ca40f3e42780f2e82dca19750cc08cc6432f01984198e0678069f81aa00d3a04d2490981705173c305a14dc879d43caa3e5d09e0054a4372a37391b9e86ae035881ad00e10071d071b0383cb29410010b728c6645bf017b00bda0608469fa1a851a8c865e03308331c0cba067a03348205909a4841808ab17e92f8705ed0c110401424325f082f90171c420b012e4082a86ad43582359d0d5c06b1035a01c100e3206c8071f0385c2ca4049247dba2498169c10b5459302cd8165e07dc43eea59cc2c3c961a22fd0f974be007cd825c8110c2b62134a2f668fce47dfa1005090c859c0bdd010552f1e5b3a0b748d674b9da1ad00bd00bcf070b85cc8200a12192f2c04154356a1ac11ace86ae035881ad00e0807190364038f81c2e16520249224981f2e0fb745a7042d5164c0b36059781f710fba97514b39961a8243210582e208f9742ce05b390f9a8b4e0249236390d9086ca435701ac40d680704038c81c280e40594a080284854243229b90a9491a50372a1ab80d5a0d8e036d01055092484f402340249813fc896f04cf219e10cbc0cdf08a016fe85fb85c18200a12190b748c67425a025b80ed4859e0930012491b1c8d8f436521ab81abe06b40361036dc0e0806c003900120d13fe8b6f423d21860901c121509a29700433c211b40cbc0cdf122f05b9463321834183c142612fe27fa090c86ad435821ab80d6206c20364042d509088499092506ad4358246250d5c06b1038c838f823ae42d6080084854633219e10cf28cf6432f032fc0cc4065d066f833dc1a9c0cfe066f02059122e89a7063ba23780bea047c449384da8200216e5098a04c6040b21975198c865e0663819e00d3a161a2db504004b7205868b6cc1a191a1c865e065f819e01a6c161a09a3065d4330219780cc2066c0338913c8268a451c0d02068602790508824922d7c8e5c23dc2854331840b410010a6c961a469b21a710d3a96e4465f81988198e052e068701a980d060cc60312813c8102c88de142d0400469b21a710d3a8cbf03310331c1a1c0683066316d38b1b04d28268a19e10cbc065d034081a18102c84f2046f0508840b21314268c1219216a85b8435881c110e0a8db603570357c09e80d8e06cb8474409248468093904014243229b92c7e049246c72363d0d9086c9436521ab81abe06b106b301ad00d840db7037281bc80e080719036001b401b7c0725035801c280de2072002a5213b02c900415420b059282ca4166d02dc22c98166c0b2f023c9693833624424b16414d90fc20fbf07bb839bc1f2e0782075783b7d0fb887dd44ab810d4145e16730b0d015d82cfa0f3e48c6258b011be23fe080285ba4b2f817311f6e861a04bf02abc0a02841e2211069a4b0c21978117c46ee0cbc044429eb0c674b348190d0b4c3ede0b7486280b31a2cbc16ce04792cad0b6f4b2f063182402483067b418a8889416e90c500b5f0318211e40c34051242f085cc832b21449178c04e6132d05ba42ce016e116de91d745e7817a02e6418682e64167808cc1212080285ba4633a12d0096a096e04ffa287d0c304926124c15bb488882c980b3c059c0597815d8afec4b144a3412e82e0c12152c5815ff466fa19c50cbc0661033c01980b13419b119bc865e03310197419ec04d14200216e50988108002e0a46f840b418a82e6423fd0900846e241705f40b8305b942f313328242a1a691a6e865e0330819b00ce257fe080085b94219010d0102c918c466321798179c0cc7034e85c18663869d825c881682dca31990bd805ed0c130b9e0b830917489915fb87cb81e08afcc11b847fc28bc29b412150a6c878307bb839bc1d5e0edf43eea255c086a15da432f0197419be0917423705795199e8661033715cc8200229b908aa84544821011281e7c8816422183cb92b8c3ede080085364333019b008aa95ce0ae7a237c2106882f051784808ae60536829b211b8145e23fe08008fff020c820bc168c160209e00b4e0a93854a822509178333219a50cbc0cc706a703518956415a456fc4dd5222215b62b5f065e19bf044d08a907ce457707cc857707ce8321a2d3ca5ac19e922041156090c8a6e42dd2319d0c0214b40aae22d38126c0b4f02d2812640b6815640a6204aad0d620da6036b01b641b9c06f50388838f80e4c054a42fc0190d0cac95700ac3a12110d8486c6435701ad00e10071c02e6243f4318c16e90c0204f145ff8139815de85cc438421c251c2c86ae06af835980e3206c006df01bf00df006314289215e80ac40b1f08f304014537216e909e004d50a30026f90b9884be070ba10550d68359e080285ba425a825b824c09231447b050d46dbc100514dc85ba4aa5212d4096c096e05c70498111ec1384435881b641b9c054a4a1f8180426fe13c608028a6e42dd2319d2a348719438d238d9291806ae06af81ac40d5a0d760369036b80e10071d06cb81b700db20dce0383010550b98854a45b7211a00938883e0280a18600c868ca7022812e18200a1b9529121b9a0b7486010315053110b9886180384218c90d5c070e0bd5040142dd2319d29788618061b053100c6294de435881b300dea0706071f02db90c868b5f0a78817310e108709470ba1ab81abe06b403610375c1ace0561020aa11a029c08484057702b18a7b4420435441ef4a7a4199822ac52143b84455466fc1978333410050b748bcf02f085380082a86ad46af21ab81abe06c20360036f8143e8512427e0121023cc180408d04eba080285ba4633a1ac00d820dbf06f781bf40e141010020aa15e80b98846805e7817840bc00512423ca2c7d16be0643438ea1ab81b2c06f4275f05ba4633a18a00c54064342e6238f90d621c2a216486304358818a018ac0703038302d985b7416e90b8405c5030d052b00c608628094214a38200a1c650e3486ae06af81ab40db804154234131b8200a16e918ce8632484401750292604154234014051b6e86dd435701ac40e3a072323390c674356a1ac10d5c06b10390838f88ce410050e32871a43570357c0d5a0d97281f04014537216e918ce940c4a1f84ea10d6206cc06d301b581b9c07060388838f80e4c054a427801354288414514a3002db9281c04154356a35790d5c0d5f038c81b001b7c06304318a18600bc212960c87040142432319d0c020b4e049b02d3c0b68064342fc043f4137c8631425f041f438cc1005090c85ba43008173128308e1745a7024d8169e06b402fc0359c137c84be082b0628031504a10a0c410050b7484b4025a812d812dc13844358850c50e3286ae036f048d118ac287e18ce86d60388838f8284a8628062b0190d246886180357036dc4ffc12190c020630450fa18600dbc86ae03c1a36dc15dc123142fc024bc4df410050b7493a842e621ac41c2e86cc035a0359c082a84680223049c8200a29b90b748c67430084e18275086b1035e01b301b4c06d8036c837380dea0706071f01c9809a8054a4278a4f1c0b9887084384a385d0d5c0d5f035a01ad41b6e071906df0359c082a8416023404f740938888e041f014050c3006434314018c50bca4f4e090c893602da04a1108448628032b218c109cc09f7143f04014633a127116dc937f441f013040a028618061b0190d16be4b120802862a026404eb10e328e374357035980d5a0d7f036f037b81bee0dde020aa144908d0047949d904ebd179e159a0b4a05b402bd0b1f830081271111c2bbe0b74863145df0114096f410050b748c67430081ac01adc06c106df837bc0dfa070a071b042c9082a85cc430c030d808d0062a02bd018c50bc20bcf050fa144913ee0479421122c7d111c0b5f0577a190d23561bd20f0a8aee0f0706c106df82879143e8c5608f30c67430081af00db0070607138114016dc89d7465386008200a12190b74936b425a825b8244692604587823d891cc10050b749330454f02a7c0aa005c402e304cc49b0c481085ac4d5c0f9c8b4e085aa16e10d620705471b0357c267a481e26a68e3746b303778999c29b918ce93344357035fc1b3e06de038e84cf40c86862803e6215950ddc86b106e701c180a948b6f427802d7c132c492a0c02061805a7818c9216a86b10377038780aca17aa0dda05650f990bce0b8311e42405040142432319d2528863c031404aa1169c093602d2812642634861a0318248b10e3486ae06af81ab40db8041544bf05018200a29b90b748c67430084aad0d6206bc06d301b580db006d906e701c180e22054a45b7a17e009d80b5f06538114025ba92f4424221b090d8686c643570357c0d6806ad036f01ad80dd2071c020aa49403184100514dc85ba4970a13c009aa09be425f010550d5a8d5e43570357c0e3206c006df018c508f205e10a250601026a013c50990275e080285ba42e621c210e128e1743570357c0d6806c2038c81b001b7c0d670242018c5082a847902f2810580a2484c103b821ef4962432fc33a41001090a853643ac81ce40f0807cd03f223f1d12ae0435051782c9c09a28678467b219780cc4065d066f83378102c8917423608ff89098c1682dd21c2824b217320b7490b542dc21ac40e0886c106df81c281c6c10100357018c10c628724030d017310bc210fd428922d7c23cc319d24ee1284085aa16e124d286b1038221c150c340e3603570357c2110071d0391119c82dd2319d169e0643438ea38f90d5c06b106db81c640e1405cc430d12488243216e918ce85c20315049a5169c093605a78169409320643492ca1ac471f4319d216a85b8435881c11216486ae030c01c74321c1da908c804844918a41f8361c16780b383b7e080285ba4358035b81b7e06ea071b042c9082a863142f082f3c143e855804fb8422823c8512831406438200a12190b748c6745a7812640a02897e02ea0105518be86b0431401ac41c7c190e246886ae06db81c10204248c61afe06de023c8a1e8200a16e90968096e13fd0ba70845048642dd236dc0e08071902dc218c9093205d40a0304014243216e9096804b504b701e2118ac0a1f436f236fd0d5c06b106db842d5093227fa0a6c8c664657906f832f0d57831821434280422f82404198866f4237c08c0420e0cfc26da194e2d9a0c020de6038811d2835886ee85af864382432167823e011db430081b090d8886c54363240f10d5c06b106b301ad00e3a10b5470f81c708f2c18041b1c86ca435701ad00e08070e038c81c8016de85b842f511d78243216740aca86ed46ef21ab81acc0d8e03628121109068464239505680ae50c674319218c50c9206520c8705f90ad9040146af01b70082a883e020f09fe85a78643823a849288aa8c168242a14d912ac04a9122f06c2435706de82dca31990bd805ed181f04bc09a506a1488388fe83360480833c04d185a391a782dc24260321c2dbd0b60124a090c8a6e4633a14c40a6404924321a1b290d681c820d5c1c76197e1a020bea31de084a205a0b340aa622f70a6e46dba1b710d5c0d5f06c701c740dcc1048227d064c0c8704bd09a50917452f0a7e889f8a7e8242a1a851a8c86610663819b80cd2048044938455853f21988345410012126205a13ce14420d5a86b0435701ac40e080e3e206d113818ef06a14330819e8269432fc353433790cc40cf609a511750824042d50d620def06fb116f86c721b210d5c06b1037c837bc15ec161617fc044e02bb011510ae890290ccd05ba455302d1c213805b5438221c190d5c06b106fb81c200ddc059242e622efc2b2431990bfc106e484f8c77832f0d3f889904808200220d8083204804882045586af2357c36041ab81abe0ddf06f3110883588df6832f067882e804d2832f066c8249215292170363a0ad215b208da245e09c21346200e152a0cbc1976226423fe094029fa102c846c122f065e1a9d081642370117448bc193863bc13584d3412150a6c84aa0254091783308d3782dd2175888d4100108600866102d04014537216e90aa80aa7020aa17310858042d056722ef813ac89d7427804d485d7864c84ef8536832f0197440b410010cc0067a084008168264051284ef05368333219a50cbc0cc7034d035381a8c42120cbc1a6a0ad215b60cc219ba197e1a2208a891020cdd066219ed0661199f065e0d0d0c6743009096835886c482dd22efc177c195a20340484427a027fc46b429b918ce8d8e436521ab80d6806e5038201c800a9485b845b7a1698860c121914dc894e0860215290b4c0dcf42dc21ad0707c1349182c867a433086a1881304928243229b918ce86c806e701c181c7c10b5424922dbd129c05b102a52325c321c37382a5442c90d6242d60caa152a080285ba454f015400f9c8b4e02dc242942b6c1954321c121914dc8c6742d8825380c86854a438ea1ab8372c1ac4383416c4321c1c181c7c10070b7105ba4385038d80b98863045df86328242a1258125c323e08008485443b021dc453441fc6f34319918ee8d4e432f01a782fb434dd0cc21aa20c2c323e14dc85490803a16d90e3a86ae0e0906480bf306440c870c360e9d05b9463321975211641ae0b728c66466fa417d0cbc05ec02f6901482dd217480baa18ca14be271a205a41ee08009005090b06610cc104c309a30d5f0e0b0d5f0db906ae0356841582dca319920ea85ed0837240c063bc14d90b728c664304218290bd8065818ef05b94633217b4827414d90b728c66432ea1981198c865e03308331c1a7e06a8034e9053829b216e518cc8cdf4338a33990cbc06610663834fc1a6e06a90816831dd0cb010300305217f02e0c12150f88245e090a8fff03e089178243229b9095a095e09250485481a0c66829b212a4089811520a6c895602210455836121b110d5c06b1038e81c18200e2dbe0c3217320c74245e090a8c6642450c77829b2196017ce305a0a6c8caf02ff060a84670415832f0d1e865f86a084d309c683570d8e82e0a20590d3a8cc7198d04990b7106ae035881ab40d880415447784838200a1ac00d88041544770483835706ad869f8608829b21490144e29fa080286b003620120d090888ee02330415829b213b84d7c29b92002319e102c8917433021984338c1968196e190e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15703 19798 == neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15703 19798 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 72, 76, 79, 90, 113, 120, 144, 168, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b36 b38 b39 b45 b56 b60 b72 b84 b103
