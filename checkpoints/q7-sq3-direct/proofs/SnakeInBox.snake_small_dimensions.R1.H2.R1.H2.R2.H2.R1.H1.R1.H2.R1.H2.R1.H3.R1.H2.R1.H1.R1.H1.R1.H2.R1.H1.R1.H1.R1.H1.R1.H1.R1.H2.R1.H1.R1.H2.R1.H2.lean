import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 44533509398543) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398541) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059465)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 100615985488007)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128104447402121)))) (.fork (.fork (leaf 97318121808009) (leaf 101716168319113)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93091568025198314593337380))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465358)) (.fork (leaf 114912858267791) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412305) (leaf 53331750395921))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 65427317907539)) (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 65427317907479))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 136903762026697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 70925010329681)))) (.fork (.fork (leaf 70925010313297) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 108807456308923179341512744))) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554777) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615707) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4424081) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4506087) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x50fb459d03ffca14e558344b381cc01d3e0ee703ba03bec0f000f0643c283bddaa641de21ffe50a72abaa1cf01d6e0eef03dc01ee81f3c07d203ea23eb81f34d5320f950fff28539559d145c073903ac01dd41efe07c203e221f180f7cd2c329568f7787ff955880ff807f207f7d543a8539446caaae85f9074701d980f020f8603fc83f59aa643eeea14e554d430f03a5c1dac078607c701fe81fb4d5321f7f50a72aa1a3a1c1d8c077e03e003f7c0fe807e96a9907dca87da257c0a220fff285394908aa628435072d8397c0e700e8603a301d211d2c0740473db4b0e944d4f64a7d00fff2a9583ef9aa234faa0c92d11b2a93219581d1f4fa60908853069619545909f2551c424a01cf9a20252331cff50a7296194fa50eb20f7e68ef87bca85394b0c0f1c873203c653df829823ffca14e50fb466f14ff80e92076803e283f980ff007ec691981f990aa054ec44f3813d813de0f5743d0353b54068885a0673a19d5861e8674033b02be81aee06a2287da337890b0d4b6a6ff2bd5a497057e2853943ed19bc542d2a5aa10b04068885a0673a19d519dc8678433a019d819de06790346035dc0d240698035101ab00d740d160693835fc0d500b062a66a2f6a42c414c11ffe50fb466f14b0c90b0a922445d022dc08b454b629bf9235d0f4089b7031c018d80f6aac0d18e70289813b44daa1eaf2f620b8150fb466f14b0ca8d0843208f221b151b1c86c843652365d0d8c0d8f0364836580d9806e406eb81bc80e280dde038301c600db806ea072781bc41c4e2ec925ca0bb85523405c14324b43ed19bc52c32a40350989b2409ba23e4a2efc174e897f063302ef90c1216c412e8832bd5156061509e504844298217051ffe52c307aba26ec09e8524b03d02a38912f40a460305026bd09ca8ba742b601120156c05e90497215e9095815e2a1f68cde24e2014c10b82d0fb466f14b0c97282ee16a29b50985234097a052310650136c8562437225dcd156d36ae1ffe07a0427a9492c1eaed447436301b900a60d2c3028a105da0bfc14c10b82864947ff9429ca1f68cde296181ba00ddc0710071781c9813744d9223e4a2efc0a280ba760ca105ed6f92060903daa32bd0c2a9bbaa14e50fb466f02be843fe401a101a436b829821705a1f68cde29619502123c886c546c721b211b2e86c606c781b240d9806e4038a037780e300e4f07138bb2497282ee166c911f25177e051405d3b1624c87543ed19bc49c40298343ed19bc52c325ca0bb850a2936aa09088530687da31f819bc52c3288d813e4a7e084940747944048b808afb1cff50a7296194fa50eb20f8729118f7ea9f3878e822c53dd87ffd3dc87ff9429ca5860f2743c881cc80f180f2603a914a2478fd4b7a99bc1dd81dfc52d61e0f05c14324a3ffca14e05d2031103118188e06240653819500e980ed707fd23f6da5bc50fb463f03378a586523307e7a1f810aa0058126ad01e5517de53b4427a813d00f448f5a430414d3c9a1a535b2ae305c0687da337843a207a269d1280d110b40ce7433ab0c3d0ce80676057d035dc0d44537f57b14858a87da3378577e8afa29cd8a468a7204372098a50fb44fd1492c1eb4898f07b7218e008f4263b4916c0eba853943ed19bc06e446e7a1b180d9806e8037701bd40e00056242ac92e50a6fe2bbf457d4d168483b429ca1f68cde101a2216819ce86754677219e10cf4c30f433a019d819de0679067b02be80d180690034a834ec1ab60d5e036101a880d580d1606bf81aa01ace481e4583016e858c616f57d8f0401696181c711c7686c6036481b140dcc0dfe0413a437110ac158a080285306961815082eca871c471d238ed0d8c0d8f036481b141b360e06070b037f87dee8562455b8f629104e8b1b0447825ec41fd43eda6460b3e291994cb4a14e52c307db23af8a55a1f8aa14e50fb463f03378a5864a476880815f00f1c8ebb87d104014242214c10b8286496853943eda5860bfa02ff02ff81d9c0b9e07eba2cf80fbc8f2645f7948cc0fcad2f102c0815402d50871c471d238ed0d8c0d8f036481b141b6c0dc60369038180dcc11e4056d215b92ae88b5e0206020ec125c89b6426c2150814ec0a2615d6899f8200b4b0c0fca858102a805aa10e388e3a471da1b181b1e06c90362838181bfc11e402b721589111e75b60a6089e7027c827b8a23850fb466f1213a38e410050a6085c1687da25bc09700782078702cf8527a053043b734b110ef2858105f7919740a2826bea23e3bda0b828fff02a302e981cee0eb6077701ee41f3e0fa607d381f551f5e07d80258014c1806050fb463f03378167c52339b155289473783ab81dce07b803e094a9409614a920a2343eea1f68b3a0298343ed19bc0f17427c82fbca5300f7a694a02bee4365429ca1f68cde21afc88682983429ca1f68c7e066f0c2511ef485420807a2bec8d2f1a5a0a6085c06940a2e580e8a07642911a13e43c9414c1a4f6874203b083be87cc9482a0a6085c0693a217300e9407692780d20a820034918a4dc526142050257e921410010a60d0fb463f010202b0a095f0398a13e417de526242c0d226a88f8e7e8298343eda41489e7027c813e013dc0511025803c68a1f68b3a287da337857a4cd854567010b08e388afa1d4021e29a14e50fb466f09214921d1fce1cbc074e04af93bac2984241d1ffe50a70232012180e5c0e9e075783ad80ec407650767a1da81d7ed2320ea30acea23f0530687da13e4167c50fb463f033788d64857c291223ae917de435f02a848dda88f875e82e021921a1f68c7e066f148290b9205ca02fd02fdc19340f8605c301718860e07e442a801604977021d20200a1705a4161552915d0bef0f2550fb463f03378a3fc87ba03e701f580960152628ffa15f26e65125c78d543ed18fc0cde28f321f001fce04b0059f147b4a3e0842c03c82584817df17e6a1f68c7e066f4ff582a8016049770079045f7847902aa5236ea3be84b0287da33781676051125ca172d8242217010c92d0fb466f144ad159c055002c094579166e5131289aa28dc0a380490065301e3112be051128d2210b023c8885f1770a92141b1c8d8f036d01bd80e44291a023e146b4a36607ae431c011e84c76c13e034331f250ce80bc681d705c1687da31f81436850c45eb063ca853943ed19bc226d24612bab4827c87ae431a0a1ba5ca1459c5234518842e0b43ed18fc06c546c721b181b1e06e406fd81c700db40dc7037b01c8821b88562455b82ad808f80ba7431e0286c0c0a1571133f5183289c226d91c7691ff244905c1687da31f819bc06e44372a373d0d8c0d8f036601b640dea0721038a81c000ac491ff055b82ad808f80ba7431e0286c0c0a07ae45df218e00c4a190a0e208e27436301b300dc80dfb06cb8158952348396090885c14324b44c416765135451b0246c0f18d141443304791086406c546cba1b180d9806d106fd81c080e380e2702b0a2ad8174e8605061ba648c15cf379a0ac8a13606fda1c010d8c06cc036281c401b9e05306427a1508f9fd43ed18fc0cde02584cd7a87da2fbc12be0b3e028881e32880c2bfc0960511c2853943ed18fc0cde288f83dec1e3cc8a245f7c2eba87da31f819bd09a6167543ee0c928b46065703a180ec40efb077f03dfc1f3c07d003f801fc41fd40feb0258143ed167c05111fc183ee9a1f68c7e066f144041f8e8afb882d50a7287da31f819bc0ace02c0ca7787ff8257c84d041b8213213898835a0fff28781438190b81da20a608fff285381dd80f040f07478701e210ef8b15603b722fb809f205162073a2cfc3bcc14c11ffe50a72828942fc0ff80ffa076781f140fa807d503f903fbc0fd88ffb4793a14580a60d0c1208622a1c46f887264727a1b180d9206e4036401c4881ea91e482310fff059f8fbe82983429c8096485b2135106c084d842652470b06a80fb4079661f4a15f02576cf5442a1091d00fc28bef21af8154085fc955299df058402ce1411d19b6066e066f029980a680a6e0537814e0837042642713109a0a1088e9e077781df80f02078609b4847e50d7c8d7e433a019d80d0c06a906af03478a0d28b7702de13eadde0c3ffca0a2508060d70fefa832141e190b6426a2025906c090b807da9c510fff03fe03b3c0fa807f21cf5047e551ee06be46bf219d00cec06a906af034784e7ebaf045bb0ee1c77108cf21ffe057c05bb816f0a0ae07fc07fd03b3c0ed007c503ea01f541fcd413e90b6404b20d59217084d807daa0970fff208707f887ff9412c0fe440867783404b03cb24aeda05a1f86120e8fff280ea1228145c0e6f039c83ab80eb00ee703ba81ee00f720f7f03e101f110f8c501e463f012c0a056857c057d83de91eee8f174298213e66e9c14c10a220f17634b813e4a04685a9234e8f7a85bfa35790ce80ce7101a21ed8258426887ff93fb1168c0742074381d841d8c077e03e003e7c1fbc0fdf03f923f9c0fe8500b4298214503c854001085804b020d8231f8a00846480f21053042be01e419fdc584a096041b0463f13fd90af80790457f03f19877247210fb94ff007e330ee40fb8961223908790829821e4109f24c630fb90fff27972287c0a6a053627c581ff01ff4074803a483b3c0ed00f06078381f140fa807d507f303fbc0ff04f5d03f3309ac1ff68f2747ff814400f6acfa527d504ca40a608fff175db3f01150c0a87053b814f809ec09ef07aba1e819f56e6020802c16d60ca01b910dca8dce43630363c1b2c06c50388038bc0e4c0715039288df0812cb7dd02b12df490aa4405e810ceb4a1ffe057c1cf503ef9406901560858132927d0b015575dd02f80b828fff07df247910d8a86c846cba1b180d9206cc037201c501c8c0e4f071388df0812cce4342b0025e85204e5660b82cf8742e901446085c14c10c92cf72465703a180e880762076383bf80fa007f003f883fa88356cf5d063f03f1d0f2284f92291a15f2680d3d409ea24f6e42888ff6a7ae93dac0ed93d720a60cf5c423201cb81d5e0eb603b281da40ebc87516789a13e40af84c631d750ace87734f5a4288c26c8288906e09c4c0ff703ed03b680f2cce2842be4e1d828887888200a14c10b828c7e0673109909c4c404b44b7812e009720e9e03bb03bbc0f02078203c301de50bec4f3b42c0cf3aa1670ef6829833cd115f60ef6549e938b83b74e7a89e5e428a101a0ad9c77b4a4f4298412c008008fff27882102408140464039703a781d5e0eb603b101d900eca0ecf43b481da884d48c7e278a215f07d88853043a8a13e49ba63aea8d5c853043a8a13e6349414c11ffe4d84277ba1d281d2e0ed603c303e381f5e0fea03fd01ff19dfe4f00427c8794a24b879482be01e510a6084f9148d02bec1f9ccc631f7f053047ff93b8d12ce0e5e039803a7c0ee80eee077d81e001e0cc264463f03b6d09f2449742be02bec99f81dea1ffe4e0120dc138989c680768078381f140fa807d507f303fbc0ff00ffb6767215f073d4203407ff857c86260baee9c6c8ace27612279c0a608fff0793a27bc0f40aebb5cf1b021a720c3ffc1f7c89074298217051ffe132d0793a14589c6e4e415cc808df0812cc0860af80869863fe218a4343234391a1e8674033b033bc0d12068e0693034bc0d720d1a035c036180d3c3be02721a1378136e4e50273f247910ac006c546cba1b180d9806e4038a0389c135e84c5274102e9d177e04c904cb03d5d0f6aa4f74294011e8113605395897b13b8324219251ffe05d49ccb05c14324219251ffe09b6437221b951b9c8dcf43630363c1b2c06cc03628377c0e200e2f06f301c540e4a0700272f82e9d0ba8055103050301c177c86250316136b58dbc10050a608649455b015890aa4082744cb8df48148c04fc213701409195e864472b515f010d30c7fc431486864687219d00cec068903470346877c0097a07ff8e1d03d04e7a8542c28f7101a057a5120c8689446d019d019f6a4ba15f4e98e1ffe41a60fcd4e2d43bb03bbc1dfc07812715ce0995ae09afa136106ae71542bfa712d03d515ff3896835445230f2d0e5f81e54e08270c1043881e4404b242e01f680f2c8530427c9125d2576cc6381eb040142982170512de04b8072f83bbc0f02078203c4338250edc84f905f7119744d7d069877b414c19c088788428b076ea025814c10a281e5a0a6085c0432423ffc18fc4de542e5017e40bf40bf703a283a380ecc078107c303e980fe00fef45c301718860e07e443c9213e487d2857c26e98fbb8224856e87ff937110af84dce421a8396c1cbe0738073b83a180e8c07484398a14c109f20afb073f239ed98c6cbb805f78150823c90dc29b980afb9ae9053047ff83bbc0f7407d203ea23c6909f336be1ffe4dbb473b03bbc0fa407d448c181f298e423c6a86ce853047ff8397c1cee074603a421cc509f24697238ba2fbc73dc2bec9a023e5e120e85aa81e7060a2c2f05c042e0a402d0dc886e546e7a1b181b1e06cc036281c401c5e07150380136488f928bbf02f082e9d9b0e064242a8818280c4a2efa0b8285d4209f22e9d0c680ab60264818502f643dd80f988afe9a0305c148ff920da427472682e0a3ffc0ba4061e074b01e141f5c07f907fd3042d18fc4d7607e7a2bee35d42b3886cecb6a65ca102180b8095f010d30c7fc43148686433a01a240d1c0d8726b2019090bc32f2e0b80864843140313818fe47c9464da1780977a0b67199d042c03cab19210fc08bef08f221b151b1c86c843630363c0d920afa03720375c0e380dde037b01ba89a3a95f00f6a92d715234053050d30c7fc431486864687219d00cec0689034701a641a6e0d1a03550ef809a4809f62694a30982760c312053d03db92b0884c5848f0f5a44dd91df80f44860851c505c0446f018a80c84c6b842f082eb8f67414c197280514268b218202ae209bb51c507a244dd013d4921c47f307ad23098862426ee1edd053044bd93419136c8a7f037324bfcbb2c182012f6088f04db24928274533b50e600e9f077703bec0ef0cbb82677046140a60955223760c43d1db6c32b42a110dc10aa048ce0ac511e41db74cd742a301cf01d6e0f9e08c181f2997700530478d22fbc2aa4432b637601508621ec37042a8123380f94ac730aa905628200a170598c8854a054b02a5c1cf4075c03e8010380822057007cb2144498d2842c264e83c6d17de2b50665383e6d490a4cb5079b213d4921c47f303d324ec10e3886c6037401bba638c12110c1017654d3b21c71089006c606db01c140e4c092e546fa184416de15e20b72058421b3b327c0f4c84f41964865bc79b416e432dc4ec20a608a7f02a1019c8201e872647272393d0e5086c606c781b241b2c0dae06fd81c081c34071c06ef01bc01bac0f1b45f78219898ee858421b3a7a656e920608030b03cd9137404f5196481e994de204fc96170f9b5242931c81e6c84f598e3060836eb0f3644dd124388fe607a6461309bc44ddc3d7e98cc24e64a89cc6585f78f1b95a7a4e68288cc60a5dc02fbc23c90cae94ee858425d0a10b0976a0530661781cf81d76078e634bb30c08dd82eb0453d029fc0ce0100f4393239390e5086c606c7836581bae071c06ef0375898748c1f0c5a2182013740f37427a8cb241e9c84c909e105c145d3a8ac82ae209bb07a7213d065920f37425f135785ed4b5c8200a121197704c1e421c010e410ec073242e0a2fbc8dd848e8260f82e9d0c0a055191cd0c1f572304014242217010b82cbec4467811a40ea48bef25ae27b548dd84bfa431a017848f9285d405d3a307c156c05304324a14509616871c471d21b181b1e0e2f06f301c800bd884d10503a14050cbc319e0a6085c14321304f80c4a47c945df81450174e860504bf81544177ca369140f11e425ae22f68080285c1637607b542be0436765e701909827c062523e4a2efc174e860502a8887440f129392196481e29184c1571438e2d7250d8c084e0212907c82e02178418fe47c945d7018d80c90a1a618ff8862919368d0e42d5019d816f686aa02ca85898483a19214572066618b3091686cbb0d790d9906020908864942d302d38169e07440763812381f74879142e0a479194a28d8e46cba15441b1e06cc03830389e53c52e481f744723439f12da917b448d9075d81e398dd824fb029821450f9fc35dd75cc92160c90cb5545ed02fbc20768be702f801c410e2486c6036481c701c9e079125b7235dd0d788d7a433a019d819de0689035f036180d604b6f064da198816ce0636113c22ded18340c2605ab30ec862740fd86432321d18dc0628967105c065ae280d111740ce74677219e949c206740677833d81aee0d7f06b3c7f68f6a87b5c190c8c874f67231380c5492960802848442e0b2ced08700439043b012542aa446ec1887a1cc996888ab602af02e9d0c0b239a0b82856242a882e9d91dc8c1f0607015e9252262d2964c07910aa94b2f82e031f24173486b246b3219d019de0d7706bfc24982dc91bb0621ecb274807a1c990d8c0e170b4305b9963104014242214c1960288cf02348249c2aa448d9237612c5d0a8405b91887a65b909c4170509b489b644bf82e9d17ae05e90563b2c2d1c7686c903864ae18298230dd18748a7f0807a1c990d8c06f2071f859a8503412110c92cafc45a7925b8298412110b828649422c12ba50d8a8d8e46cbb0d79523406c606c781b300b4c0b4e037201c080e0c0e2794f5048442982192595c085a6246c91bb00a2885ce0b7216860a6085140242219259580a9bd65698491d836886e445a701b1888bf2a7a080284844324a1c410e22871243630363c0d9206e403830393c09b489b64807a25ec169c0827455bb9f9a54092a850e208712436301b240da206e406fd81c701c9e04da44db329ed0802848442a90209d5aa64aa8061da2b79201e848e089304844324b10a1169c22b2575f019a861d52a790d8c06e4823104014242217050c9287052549a15440aa40ba74413b2a2d6a9c12110b828649456d22b6d0c0a0ba76544b2365169d294a080285c1426d226d990b20bd705eb020ee0ccc1c091c0c86c606c781c400dcb046241ca158a136cc43925290ba78242214c10c92ca4742d302d38169e07440763812380fd48fba42a801e4517de4a512532a1452226d298d0d8d297e0a6086e406fd906302b1414c10b828705038812948174e8605056d2381988be8d8f02a1038ea427c2ada21b4479110cc04320362a1b180da20702056d22b6d0c10112691f649cc03c723aec1f6ec9f3079ba13d4947048d92376093ec9472291a427d042c94650bda123821c490d920e4f0807c9ce8200a14c191b224fb12820bac114f40a7f02a1019c00ce4100f4393239391c9e86c606c781b240e140e17038e01bd80e0c0718039101c2093faa2b2430b12845106e4a0114740f4e8200a16e4104e842504270213c084c057a44d7a17b115ac0ad705838168818f4a7a70b230401441b826bd132cb69208028c374c5a0641593ea0827441b820d976bc1005109c9dca0802853043040a5350890088f121c1278049f649db4413a10b0084a2eb05237019c858c098b4025f229a85ed017d00be21eaa4617c9ce8200a12110a60c8d92376093ec4a0812474413a24b90a84045512372138a42c080d1758525dc1e3e875202a810c2491c0842c24e1a2f69770c55480a608570237609410490a4998453d029fc0a8406700807a1c991c9c8e4f439421b181b1e06c906cb01c280e380dde0384037589350860833e105c143c4a26e82724490e23f981e29184c1571526629bb82b80a2b2478b22afc17ad23964270871c471d21b181b1e06e803770381843a2078949c9012110a6085c1426f124388fe609ba03c5230984ddc0f1653d1014b022e484f04b6fa1330115c0ba744972181416bc8a660a60c72345f78554808b00afa24a2925b091c0432b42a143708200a12110b82881a024601d810aa046ec02b121564156c0ba742ea018149294a034445b8339d0cea8cee433c321610ce806760677819e48f92868c0356034581afe06a8063702c1a46bc14c1490a4926109c2150a0bdc12110a60842c21afa10c80918076042a811bb0490a49260b56a84e11c9c8728453d029fc0a840d8f06cb037781bac21d10c3ca26e81d4e84d1027a924388fe625e70ea9071c471d21b181b1e06e8037701c980da40e0610e883a9d09ea0649426f026e80892289e0657a1844921c47f303aa29bb84de21d5a120e8ce74677219e90ce80cef067b01a180d180690034a835780d840d1606bf8359c120c9f8a0b84481e8200a121108700439043b01cc90e82873e42a802fbc91cc86050607017058dd8190505d3a2ad80af487055d3b0706923b056e8266017b13dcaba760e31404b0fdd0550246522fbc2aa4435e02b132338956c1b912a24ecce120e8648459b288e40b30847e048b216e816cf013208028484429830e502e0d232080961e5a91888bda242c080d1770c100591601706120e85c043242bb85490a30fc23e4a17840c848c4f17d2a326d0ce80b6703430356c1abc479016f7155221af01589156e46ec055b0209d174e86050e9283198177cb5c90b578714a443a58452c2a8bef127d9226c15f61f8a606c853042a1019c8201e87264727a1b180d9206e406fd81c700e2409b64923847fc4abe0562521522a98c82d1056392c241d0a608648428c014641cde0758077381dd40f7207c203e3109a10f7c8c7e243383de987720afb07bba3c5d8c3c30c342a10403d87800f47427a04afd2b26bae61a770511029823c5d8d328a2607ada18e042f8b066434e288c101a5012c76d417050ba5042e21c0170619ce8cee433d219d019de0cf606bb835fc1acf05027408170615f60afa1d4021e290a2205c063faa339d0cea8cee433c219e90ce806760677819e419ec068c034801a541a7606a906ad835780d6c0d77036101ab01a2c0d7f03540359c900e0b06240f216e88d94890742e0293850baa0baf209f28870448489164290814a89b4c241d0b80864845bda2d9c0b680c9b496682459087c0937446b811b0901ca4e142eb449882e021921173484bc06370271d0cb2190a0b8086486124b1ff416f6c75e05b382e6919368c6e8379090742dd02d580b54473b448b2226e3c7d06345cd480d0659205c04324292145dc2b1ff23df0ef0516ce05b4064da4b348f8a47c94637017880c848659062791f650ce80680034a834ec496ead3b043d22b482002241d0d120d4e06ab824595d628b06059b210f81a1c8479033b0205d1a3408d7126f05c047ff82e692b6a2f6e0b8085d602ea904f90cb88b2f111e0d8682e0219218f3c85c205d7904f90c6c0c9b42002241d16b447a4433a01a241a5e06a106a701ae4122c8b0618e70b0a90a54089b0277210902ad410010d0c0695024124ab108f2a51a0b80864863cb219680a420b5a032128a94f8c4241d8200410a433a01a181ab6223a120d05c0432421708827c8638031b0326d24988d7e4295019d81a3c0692034c01ae8629a31ce513747344677835581ab40d6e06bd11dcc190e8c8643140313a080417011ffe474c23af02f6d18dc05e202f001909189c476345b3816d0467892cd021f31ca85bda35790ce824be452b1e9e82e021921827c862805d7017540c6c058942ca82ded1abc8d5f433a019d80d7c0d86064da148432e410010c9085ba02d511ced827c8636064da49310d7c8d7e42950226c0ce806760340034798e5c17011ffe0bdb6080017880c8485850b3104004483a1a081a2c0d1b068f81ac01afe314c42dd02d58122ca2b9044db1cba0d5231f80f2b1c8a0a230db20a231c7a0a6084f905f7c707a38da279c8626baf28e0e8bda1d242c175770c10050b82c6ab2383a259c12de04b803bb03bbc0efc0efe238421db915fc465d09b142391ded040142e0b1bd90a8c054a054b03bb81eec0f9f03e811bec84721f3215fc0f9642b1237ed8cb637fa8de2872e039801cf01d0f0db28dca8464074f83adc1d8d0db20e208712436301b240e380e4f0807a138a370a3abc0f8045230f1946dd45a301d88892e1e468db007dc236cb1ab478d51ac83c7414c18d80c6ad235921d841df4220446af21ac50a280674033c8339c1a0d1b1a17348c6e0643217882cc50d001f8ca034092283ced15ff069e1e34079003a891ad01e3e8edb86cf0ace2133c239832421909162e863620b30584076dc34a82003105508124692211c875e83ad01f3a24bc1001120e8530440701020086a0489072d8397c0e700e770743118890e628514234c9148d8d3039ee1eee8bef8681042c8cab0e4f61e021b240e2491c20800890747ff8119008ca0466046702438121e0eaf03b101d900eca0ecf43b5119b908580530475d2144409028bef02c090d780d0c9552033a0355c8656ac4702a101d5586e0855002b121564880c14c10a2208ff43432343d0d1086740677833d80d7c06b006bd90c4117b40eba42c090d7e1bbc1b912a24ad720d8c06c90393038ec201e0afe495d0530432423ffc8c90861e064b819300e940e97076b01fe80ff884f98a470fff230da2f6809ac0b3e230e83ffc8c720ffa03a481da00ff02ebb48f224005764c2fbc0e7c04004483b1899086c086e024481d1408bc86804341234190ce80cef033c81af81af406b18b2b0ebb03f001f708a49148e080089074407812262eec3ffc0f888bef1eef053047ff916e88b8045ff2308a1d600f8887c6027cc5faa305a3a7c1d6e0ec603b3113e875f42ce82306460622fca1fe6302414c109f317221ffe078503fa03fe9845c3f3e145c077403dd01f001f0d13ee16740fff22f2239bc1dce07b807bf81f040f8407c447bd23ddd877211e4436421b241c9e100f22f2a16a443da2dfe61281efa0800890748c191771101e048903a2908e473f5170d23c886c543642365d0d8c06c9036601c701c9e0e2722e43172d0bf2078007ef908b83f2d148d168c101222310fff078301fc81fde42360fcd07dc03ef1125d75dc1cc00e72073c074383a3889f439fe8b700b3a8b4104844298219251ffe04960517028d8146e051c051d01ce00e74075903ba01ee80f800f8607c381f151f1e091b02480329809f3143a0a608fff22ca210d41cb60e8603a301d211d2c04f921af8e7b8288c31087ff915fc1e0c07c403ea01fc81fde2ecb0ae305bd086cf0dae0a6085c14324a1828182c0ba74657a185009920a5e2c290530427c914b08aea457045a303a1c1d8c07f421af87dc839c81d601efe07c621af8f7788c1915ad1d1c076603fcc5238200a12118aaa8438024a81cc00e98073e42c0814442b8c16f421b38baf15b0e0741427a82dfd0aa00e6742d4018214b8d15491d3e07858a4709074242314b90b0245382291a249c0a2215c60b7a10d9c5d78ad8703b0213d416fc8b7f42a803a9d0b500608123b0558110ee045e42531290876b847915d7886c5427a813d00d8c07a247ad21c715c4c3aec0fc1148e1d1e0ece2292a1b150d8c071c057f16a888f207de85f787de824221925892e8496051b028dc0a380a3a03ba01ee81f0c0f8e048d81240194c426c463f0337889f6c50e45f787bca27ca10b015fc07bc48f22217c0d8a86c6175e2375c0e3804f5027a01e650f48860809aba40990c2030de1ef68b3a84730b3a063f02bf8898486c546c72365d0d8c0d8f036601b901bf60e17038e01b680dec0706070f81c881c4e247003de3134c0b82c4d442a882e9d0a6085c142dc8145009b48bd702f4830dd15ac05b80af105b938ef053042e0a16100aa0056242ac82adc7490847c06778353c160c43ff03d722898143685ea0c79053043de22fbc0a2805112254a1548897087104363419a8200a7cfd12fc06e546c7837981c0c0e1b0390014050a04883a0473859a837682b7e0802882762512373d0d980700055bc49b8200a136910ac449c436301c40f9fc37ec0ac4855021b38f7e82ea865c824221925882a85a605a702d3c1df60f9e03f803fa8091c049120d5a31f819bc0b3a0aa4814c10a220fba620b216040a280fba623a210b023c886c5436310d9c5d78870203f5213d40aa110ea0802853062269113c88ae0827622f82b6d1076088704db21b910dcaba1943630363c14f40da6038281c400da510d60e048e0643630363c0e0a0710037281bf8909c100508180ab702b121bf988408d8f0302a4bf82a810d9c3f5417050b7206c546cba1b180d9806e406fd81c081c2e0e2704db2136988720ba745eb81589158e85500b433a2a15b505c143028177856d4307c2bc410050b828ada456da18200c0a06160224a2e9d15ec840c041d8a3a0457c10053e7e897e107281c45104e8d8f0214b1f98200a17051bf68700436301b300d8a071006e78e814413d08b87e3c10010b80c3e9454702a3c0a90054903e881f580b880b8f2132a31f819bc07ca45f7854980a60918321fda28981ebcba48423d033bc1ab444061ffe051121a003e5d2d7c167646af2357d0d608674033b033bc0d4a0d6e05ed8321d5900af210c910b3b219490f6519b40cde0533014d014dc0a6f20d71099081ea936905f782bfc4068ae6a0a60c3b720d710990809640f545f790f210b02435e08f210cad144c0f6f5491297b860ba98ee0fd0a8c91768059d91abc8674034490ee60e2c1c991c9e86c6036481b900d900712819b0a1f029ac2ce82002170118fc43a1425a825b81dfe080702e2817200ef09185218ca160486bc11e402888a48919de0d3a21238b11c3b9417010c90c37642fd02fdc170c05c607ddb0c1c17de07e442c090d7e1bc494108656ac4a055b02adc0a820542053b0209d4270871c471d21b181b1e06d906df01c401b360e06038a847fc174eaa65430282238177c892e458d1d20829821452195d0dd1159d08ba86a2436521a9a287e1b6416e442708e3b4cb6a136a1b3c34a96c382df916fe85b42521291d147bc33f8298210b086c0854221aa2eb08288c35d88f2258058a850d505d7096f40ae30b61c51688b7e45bfa49f8c59445148f250ce9869a8bef123830c592c001c4a868043165d0b100f93470a4894bdc0cef0677080d05b0e1f8a05bf24a405bfc1606195c80d02bd295f01477a49f85bfc3ed917de05111d0b0403c86628584057f880ae1984c0a43f1506955d7c217b1072aa3050e2493ec5d7ca6fe0b80864842e6030f8187e0b8705c7106bd18fc0cde0928a19d019ce0511101a0a2fcb96c1de92d7c2ed084b30fbf03bc0bac1861e80d20a60898f2d9740e8190f0ce74677219d019de0d5e068b22239657abb0e08bc14c1159c42f8450f815000a840afb025810bf47ddcbb392b841e4917de0b3e21710c17c7eb412c01674053043c9213e40a220fbb45f782bec85c40fd66171b0ba523c8960160bf305f427a013d4201e87aa56ad8f3e9d502bbf820023ffc0b5210b145bfa2a6c1abc86b04af8219d019de0ce70687835b81af4081745ed8321d0844058809030fff02888144083704264213410b150efc41b00fe50fff215583fed0f92078807b7a77210ed807fe074d01f641fee07da076d03fb81ffc41aa095d81f8573c20b3b146490529085811e44b00aa5987ff90a240ff80ffa03a403b3c0ed00f0703e281f500faa0fe603fc01ed51e4e8b3b20b303ffc265a0fbe614501fb1167e410c51be21c991c9e86c6036481b900d90071208f241679d743d8f8200a14c10b8286496025a25bc097004ba03bb03bf80f040f0e077321db909f20bee04d7a1b910dca86c606c781bd40e4c0de62137032bd14b6977a0a60852446f5404b0f930c7e5d97404b0ed90afb84730fff837716be17684260a02587d987ff8259c1e0cc04b1e1f040042e0220581cbc080702e2817201ffe167660908e9211abc8d5f4677819d00cec06a006b70351c0d4a4248428882f6c3e1a19220a23091608f406380a11064847ff82f6c153e0c874643218d819368b57032c82b3d5e3e1596846c8e5f074f421987ff908b80e900ecf14648bb402cecaecb8391422b421a81cba10cc14c1839c84f920f0908951d2d086684468e5b8433422143a34219a10fa39de10cd08751d0d08668436873884334214073d8a3245da0167646af214460e3c2fbc81e0168417e28144483f8167660908e9211abc8d5f4677819d00cec0d4f06ad035b80d120d47035290698160c057002b2c13d82002241d0a6084360437021bc83d4074060f92150982fc2bfc49f608be427a813d01ccc873460d93ef682e0216a416fe8d5f433b01a940d700568454d41c482002241d08ca04660467010140a2206484240a1a191a1ea86b033a033bc0d420d57035f01ac081dafb1e0e62051103a88a3245da0167646af219d00d123ae85d630b9a42e0222f90a6a04f5208cac0e90bc20c4e0c85077503e23012c3e4410051ffe082620868749927c9033d0dc895127415404b0fed404b0ffd404b1fed0efe07f33012c7f7414c1809604f90f2d097a82490afb74e505c160ca0baf842f6056250e2230ed0e208bb703631062d0dc843ba080286c507178209d132e17b21bf68700436301b300d8a071006e7c1188b598648828a20e5a0c121b180e200726080785ab524580e3a528b856286fb037edd74c389c81dc1705136c84da44bf953385530319812fe0bbe4b9709b68200a1c411c4e86c6036601b901b2e04da5cee89b68200a1369136cc1674265025f88014de602e0c1001120e853047ff827bc09ec0afb17a501e811eaea8260b3b2e1ad10fe0d5e46afa5530117c8674033b0205d113c089b03448351c0d4a041602b2a5ce8b56104690dc886e6436301b240d8a0726071d8baf888c432195dce321e600217020b808648609881909190e863606370326d17348b57030002eb8567c241d0b80864847ff8bb9c190c85d605edabe950bc4065902cc287f4828493e4136caebe741506be4360a19d019ec0d5e068b84310b3b44cdc2e0c16a56aa4bb24f9fcb0413de6103b43882389d0d8c06cc036a0365d8885012c7fbd012c74dd035e04b5012c7ff417010c9086b2035f0be2d17348c9b45e38295816ce7a7a0b80864846371f0a8483a19600b5416c145bda2ffc0b681240122d0fff20760fbe8920230c87ff903a43a4419211aee967d1af5167716ff404b0fc30699069bbba9a0258e9a97630c86863f1036881be40d84200a170512de04b881b70649437221b996e3e373a135e1dba15fe07790258404b87ff9012c0e900ecf078301f500faa0b3b8195053044f7c0cb8298213d92e64491826d502b08182857c2062a279e02943ffc3f182ebb60508f27975db02f8265b02f613cf023a0a608fff089d83c9d0a2c15b31ceba3ffc0e208712436301b241c8c0e4f188f01ed54bdc98ee0a608fff02161027c1f7ca03457a503c9d0fcc851602bf017e023b081ee0a608540101a23ffc5e940fbe5cf081f990afce1d61ffe07ec42cf101e113ce40881cf5080d00a608fff0793a27bc0f40b9e35d77057c2029280d108b408b70673a19d519dc8674033b033bc0d180d5e068f034581afeecfa0a60851507ff901681e4e932d175db018d0af837a7436301c4080d00fff057d8c43c3f3437fd0e008d96036601c9602a4a3dc73d420341ceba1c410d8c37a750c5214d602ac4cb41ffe0f2747ff8de707df43ffe029c373dfc44f63d898414c11ffe0f2744f781e8173983efa619a326e0802853042e0a33987ffa854602a502a58152e0e77073d03ad80eb80eee03dc83dd81f3e07d007d303e9c1f5e07d8020701044173e40182017a13e478dd00b515fe3e5a0a608f1b45f701458804e37241f2d0b37135383e59167e0f9b547b9003c4068113b10c5214d47b1e2b830f990ce756ac8cee82be014c11f2c85f6078da145809f23724459fc00e84333719857d81f31569e24e64216100181e6c84f57ffd3f1a4304038e91b1e0e06070d82b69452c72de73983cda0a6085c14324afe590ba005f905fd02fec0bfc0bfe032a81d181d1e0765076701e000f8407d207ef81fe8173c0c9e0328814547fc68bee1e4d3fbb459b810050b723fc842be02bec0c3487de43f2a1c711c748b3f03630363c0d8a0705070f038181c361e9942af015480af485784413a11542dc41f790a608b3f07ebafab873d4203410c523c990a6a04f90c258e78c79fc14c17f7084f91e4d0c36438e238ed0d8c06c9036281bb80e4206e606ff01c90191cbfa943ef2479079341f797f46857c057d82b1d2a281f967f3c07e542c082b1d41ca3c9a16762f4a1413080d07456063e47ab29bc47934e9810bec3f5145a303a180e880762076383bec1efe0f9e03f803fa81fd6fe1a136cb9eb09b51f8c1fc182bfdfc0c14c109f21e466636859e1fbe280d176bae7aa4e7e3f6c43c8a47913dbcbf720af80a49915f62a281f8f053502880f63c1ecc8fc759973a2a83c8a80ac7ec4853502880f63c1ecc8fc759970a6f43cf457c0434c218a549321a191a1c8afb033a019d81f8e8689034701af81a3429bd1df00db9c3cf417050c92bef1430f01888188c0e9603a601da81dae078503e303eb80fe807f9059d82bfc7e2e8530457d83f3d0a2a05304323239190e488725436301b241b2c06c5071d837381bfe3f1a03d1213d40f2ab6e7427c8479009b4bf18501a230e9276004c5059f8339d18340f5a47eda19d03d86868c5c390530427c17659f85853082982fc240c8a8e464392a1b181b2c06c506e7037fc0f2a8516027c84791b4ac14c1167e0fdb5f570e7a80f2a8516027c819191c8c8725501a01b181b2c218a43628373823c8a4ce0b02c7ca080291e404db21369099054ca080089075f56a102808c80465023302338121c090f039703abc0ec8076904030101416760648457f87e307d868afb03af2fad90d0c8d0e457d019d00cec06a106ab81af81a7e06aa1f63a2d9c0b740c9b5f5ba2c590b148c56153d05c042cd294502ccc2bec3af414c17d78beae0240a14400ea2bbd90eab0530475fa2cfc4afa84f90ea332141d7f05304240a12010a20042c03a8a1d5509f2a6fa740019220800890742982fa09086a043604370122009120e5b039c01d140e940b3b0398a145809f20aff194d22cfc7d24842c08f22c54049f21ede45ffa10490158fa1c7d1c8afb7d1108be4340219d00d7c11f917e28a6fc73f413d409e80e66439a2e828805cf9551d0e0ec6077d01f000f9c0530459d8f9ad08580790428b013e47ce4857c1d73a20490158f9bc537e3f1a40688afb0673a4161102414c17cc2857c0b09214540a60be63427c879090f88a6fc3c8414c1440886b046778343c4c7607b2451381e410a6084f9057fb3628483a19217c168a2e0517814680e720758077381ee016760530478ba145809f23e4414eb8f7a857d8f8ad14de0535027a813d00f308f475f160f8dc16fe85a9057fbd4986af21ac143da0674067781ef919ce0d0f0ad98c1c05232a4120858f7ae15fe329a459f81ef90b523e1c1f1007b9c0f30a4f908f23a028683287950cf20a6e26df042c101a280ac19ce8674034a8357816f48b661d01048790f308710443f827190d8c0bff2f51040042e02f641102c04b4025a812d80e600e9f03ba03bfc0f0808070203017207b56842c029823b6d0a2c04f9059d8f69515f6282617680f7a57bce84f5027a03b790ee0900b457fba0a877ba2cfd866416a415fe202b1eda8a489524c8cef06af2357d1a8c0d5a033a019d80d120d2f068d01a587b8abdc9076f2ebc574140710480581b180ee0871c044f02769183430ea120e887f1d790873c45f4241d0ab43a02076f2ea0910fe3af21465822f909c089164b480251814ce059942c304818337047e50d7c867403460357816f4a33c5d010ebc876f414c11db68516027c82cec7b4829d70ef50907457d8bb402276263b1500259d90ee48535027a035793f14090643b8219d0131e0689048b2236850ea3bde7772f61615f6312d1624aa09823f2f2b608028ab702af0209d111e2b7e167604581e758f5ed0e780eb703dd03e691e3495b3764504014242214c17a6c89e70537814d409ea04f41ea08f57908240438021c810e809280e9703a0a1cc91cce87354aa082cfc0a2c12da128ca5d940af830eb1cff0aff1ea10f5610eb20f7e4fc62a3e8200a12110a60bd0a02982f52427248f1f527c82cfc4a5a8a7b18830584461cc3c7a0a608516194d22cfc1e7487a8527cbcb487c73cf1829823a380ecc0f8607eb23cf90f548792459f814582b66c31a7a568e8e03b303f59167e0aff0fc6095f557368afb190a07e48242214c17a3c8494074b81d050e648b3f028b013e415fe21ea1ce60e6782982f4490eb20f8e07bf27e300f18a73f059f813e479aa857c4afb0aff0200a12110a60bcf11e040e6dc7a0888cf0235012300ec08752428b32fa82982f3e01e3e8b3f1296a287c14f62d5a4b08a87c4620c33280f130530428b0ca6979aa8b3f057d885283f1414c11dac0fda43ca22cfc09f2ca6a0a6085c043242ef6079908b97061f81884192c0e97076b02bfc79a60794427c8e6dc0a608794428b0f35515f6214a1f9d25f00b3a2a6882982279c0a640535027a886980f42879450c5293e40a2c862e0b8086485e4ca17280bf405fc074701d9879580aff029821e490a2c04f91e59213d409e80f3e43d5244b0741411e42017214a03f222bec572e08bf5cf40460829a029b814de15f010d308794431486864687219d00cec0689034b02bfc0f248530428b013e448e8874e080085c0457f8f1f1151c054802a481cf01d6e05c41e46229b814deb54a79100530478d21459da9c19211ffe0afb02d48e1ac2ceca9224858a357d19de067606ab10d9939f8f13d143e053502988299c0a203c081e358f1b80f628f1e475f039fd9b142bec5e9428f7553f0401424222b38766621f11b2f0f1810870043a1e0ea8435cf1cf14851e0bc5c426f363883c4a5d950c10071c5091a73310d8c055e02b001c41ac44a6f423c839a1740304014242214c12be021a614932b07c43148afb0343234390ce80676034481a380d6406be068d0361877c03c081e0aa233c08d20ebe43a9284e10a2c071c471d21b181b1e0710039303798120e86484324a9230195e8662064da16a8778285b4048b2b87074400ea74bf6a2918200a12110a608438021d039fd1cce84f8421b040142422f020780a8438021c810e810ec0732473fac91c1cce897a56b50530427c0e685d40414c174523be2078f284e10e388e3a43630363c0dd00705038801c980dd80e56028a8241d0908853058e108491122c892f05ab0b870125cbbc143c4a2d98148c06080e66264043874855e61fb0530428b3bde822e022d9d9f4852849f611e41d010ca403ce413e59b141ce80eb207ba07c303e384e7e1f8c057f81e310a6084f912b92eea00d8c15f003628a49923c80afb07bdaeb91537a04f56615273f05bda35790d60867406778339c0d12bb3208583b2f42be0ee9d0e74075903dd03e181676078c42982145809f23a7f459f8ed747bf427d8284414419afc1005090885305dc08eda1119e046a075b81d981dac048c059d81168116e203443a92339d0cea8cee428b013e40ce8067606778cbe80d180d5e068f034581afe3b3e0ec108da090304004211011f80b2c0817420b058a839e03a381d2e0b3b029821168116e203443992339d0cea8cee428b013e40ce806760677883810d180d5e068f034581afe0b3f1d9f074182982ed8015f63ab4459f83c7d0fc4851675a1053042ce01455dadc1168116eed420a608afb022d022dc76a63b5043f22eb403c9414c11f2ebad01e3505c04324280d119ce86754677219d00cec0cef0346035781a3c0d1606bf8ecf9187c0c3f03103b068483a192123f23b3405bda16d016ce0916464da2369866cecc4483c1b912a2aa39216ac16f54491040042e02ec3d151c0548039e03adc0f7407d103eb02cec763a0f9a459f814c115fe257058972b9d829822bfc1e348516027c880ac537e3a0207cba1e690b5210b54a92256c08fcc17010c90badb461f030fc0c400e97076b02cec120e8530501a21e5119ce867546772145809f20674033b033bc0d5206ac068b088e4122ca23707ed22cfd87a411056054e828cdcc100116f4924c44778253d090284214e6705580ac52f4a40690d5e433a0339d01a414c10e74075903c623ded0f32851602c0880ad4decea98758ebad51d6b01671d68ceae029842cdc75a28f861cf520349d67a034827ca14a82982e7a91d1c076603c921f910a2c04f953af20344673a33b90ce80cef06af034581afe0aff1d5d22cdc167e0fd64bd305305d5a21d640f188516027cbaa982982eab90a800516078fae9dc78f414c141c084f9078fae1d478f41ce81ef6858174ff05c043242ea110bf40bf702e30241d10b42034459d8339d0cea8cee433c219d00cec0cef033c81a901abc06a2035301ab01a2c06a810fe824592b8605b404778156816f4859942d48b06901a22ced464c2dfd2cda42d6264014c273e820fb1d3ca1c951b2c0dff6d2b37a74a8aa0ef90f912ad83630363c0e380e4e2d5b059e1464880d074d205a902cf02dfd519228265b0f0cdb0337029980a680a6f12ed25f69cf5080d02bfec3fe167605305d23aa4c00fc00eba03de03ee8265a0fbf03c723aec0a608516039f01f70749a857c057dba0f83e5039ec1eee077807dda6a886bfba0382982e8e91cec073c03ad03adc0f9c0f9e03e881f581f5c0f1a427cb9f8829821ef00fc00ebb039f03ee80ef00fbb07bb81f701cf60eba07df81e3909f2bac209e894420c101e7a1b6c86dc46dd21b180d9206cc038e01c480e52a3460b8085c145ff8181424808ba7462b232e82e0a1b91570e1b9a0e4c8e4f436301b240dc806c803891f3f92f323ed90e3886c6038826ac837221b990d8c06c90388125796a98ba78969238388fca922923a2fad88f48f2f83432343d0ce80cef035f01ac023f25c8e085215e60f9407bc03bc03ddd75841b910dcc8dce436301b241b2c0710071d81c95117c97182e0c33b94416a4760b521242043d82dfd467ac3ce7398857c73b70fff099681e5917de3fee12fc04c8104f0aff07ff82cec504ec4c273a41f3f4372237390d8cdea60d8a86c8436301b241c8c0e4f416b053047ff8e6840f1007da07f703a6c0f2c8ffb43e483fdc1db40ffe05f7813e40a2839a919b0080ac73668b37736d0a6e629f29bf03f424aed413cda640b82a02b0f9fa85ec1b9e8c3b461d21b300e00831e201e87264727a1b180d9206e4036401c490b9c14c11ffe132d1bcb03fe80e920768078381f140faa0fe603fc03c9d0a2c3989454388df10e4c8e4f436301b240dc806c803891f40829823ffc70e88a86053b814f809ec0f57459d817050c928fff139f8e1ac0fccb95148f2256cc134c04d40362a36390d908d9743f62c4cd0d8c0d8f036481b3065928714072301c601c9e0e27028801ed5416a8560055f8e56518bc0c5b032202e9d195e8c270bd905c14324a19190c740c760657a2e9d0c122efa0802848442e0a19251ffe3880459f81fb16266b2c942988299c0a2007b55c6a0e45509a037fd04cb02e9d0aa20c5e1c90a39191c8e86c606c781b141b6c07260396037981c0c0e1b038a8209d0a04850545df21428142c0471041d01824125cb1864657a8cb1147ce2290de48de6437a21b181b1e0d96036281c980dfc0e2e1bee85629c82013650dc886e546e72373d0d8c0d8f06cb01b300d8a0e2f039301c540e4a07001beeb7d28200a12110b82864942dc825fc12fc0ba7455b031d871b88e464723a1b181b1e06c506db01bd40e0a0e1e071781c982dfc86de072b0209d7128136342f6223dc085004fe0613824b90b700caf42d8012850af2856c0cc306465c4a21bd91bdc8d8f06cb039380e34e12a080084014324a1c410e2287124713a1b181b1e06c9036601b900de40dfb0381038681c6c0e46037b039681c9e0d971c490136512ec097e0413a1080156e056242a60e2500c8c8634031d032bd0cb038a1040ba11b810f4041959f5219f119f48676067781a041a5c08bb44eb04e08483a339d0cea8cee433a019d819de068c068f034585c38233c19be09168322027f850d4100509a037fd0413a15480ac4b88a462f38888323228582814192518b606440657a305c3d328ae70573066c8200ae1e10e208e27436301b301bf60d97630120b35887a1b19bd54ae7490443ffc70d207e6459d8e1ad14cc053405370828906047b9d15f69a3a1ffe0ace1bcd8debd166e0b3f03f629cfc7048856008f222afc0d8a8d8e43642365d0d8c0d8f036481b300dc80714072301c601c9e0e271c23826bd12ec381603daa17050c92897f6f9d05c14324a3ffc098a04d11c1f214400f6a89966fb1040047ff8869843ca15f016ad2862963ca868642010b02410f4067407aba22ed19fc0689034701af8131e045043daa23bc4572381644bbb13b82e0a3ffc6fec86c60372026d909b489761bffa365d0d980e271c0b04cd43dac3ffc4c76851003432343951ee95f0033a019d863ca86890693034680d2c06b81604821e857b0a2c3426e013890a9c05aa0c05040148f2a3ffc099404c803daa3d5d0a2032c9677305c147ff81b140d9c06d90388038bc0e4c1f3f4372a37391b9e8d8f06cb01b300e2a072503800df010a2007b55bee815896fa48551520105c14324a2ad80abc11ff05d3a31780c8c8bbe431d01824657c17050c92856242a882e9d18ec05ec43232309d1bcc14c10b82a6f144c7814b00c2816cd45d3a2bbc82e410050a608fff0af80b56963ca841416048209d1eae8ab7026401158516616cd442ba14b047d4de706f4e86c603880c43d1bfe8d960392b1318200a1b901bf620b344db213690ac88ac74713a20f810ac447243f6479215f431f8459da1ff84db24cd426d410050a6085c146730dde112de04b8025d01dd81dfc07820787017380edc84f9028b026bd0dca86e646c781b241bcc0e37071d830ed56b806494306232fc1974140a0802853042e0adb9d0a940a96054b839e80eb80f7603e803e9c0fb0040e020882e7c1e3684f9028b0dc6510cc3724459b82cfc6ebc2bd70f99375c43633745824221b440e040e1a038e030e9276024ae4308839391b1e0da703830387c6e9689170224b18682dc816e09684121151fc893e024f0adb8242214c10c928db6038281c980e5824ae471d21c791b1e0d960369038181cac06fa1b94832bd0c22057845b7819a019ae092e5170815152710093a15b70530429203038453a044934ed064942b0a37ed1bfc8dff436301b241b2c0726071d81c9506bc93991bf686fe46ff237fd0e0086c606c781b241b2c06cc036c837180dea07210393036bc1bcc06f9071d81c941b9e0c3a486e226d90c92b6f50657a333c19ac13344323227f813fe0a1b49c8047c8242214c10c92864e02920316c48f48c8f459f818f9142c0a171246285602a2c14c10b8286495b5da2fe817f605fe074783b381e4c861a427c814580e388e3a471da1b181b1e06c9036281c141c0c06e606ff0479021b889b65b6101f956d2aa932059b82cfc4e7e0fd750d3057c18d3c1005247eb69542af01548104e84290af5053042e0a19256d288622062301d301dae0795427c8145848f48e46439221c950d8c06c906cb01b141c760dce06ff8479052663695459b82cfc4e7e2d5a47eda57c063ca93b016048f5a838821b180dc80dfb10728ac78200a12110a6085c159942287c14dc0531053381440666c365e1b1c210e010ec0494048d01cc91cdc84f91b38284e156b82124438e238e9167e06c606c781c401c0c0e1b18c3215800aa2290021b90e7f5b31a1b180e200726088c238ed0d9207241898a2cdc15f62f4a550b0e460f73a2bec504c8b37630304014242214c1119e04680234811a8124c048c03a921d5909f232fa03b02aebc6c840ebe42d48d9242760250b0ea905304324a1c711c7486c606c781bd5b1d414c10c92a13858d681c711c7486c606c781c981bccaa8e0908853043242cedd150c0a77029f013e409f409ee03c603c590f148b3b15e2ac8501e3eb3b95aaf8d7ad0e20871143892389d0d8c0d8f036481b301bf6071c072301ca80e300e5a036e0393c1b2e33681b0022ffc185c22b24331018e80c8c866c431282d9816de235f1a8c824b91936924c04978931c35f412110c92861a4f5603068195e8658062d81985453a064642d4024b90c6804a219f5221e8087c102a519e011e519d410050b82b5bd455b02adc174e8605062f015446b92061a45738d750104e86c5436301b440e040e1a039507a650adca29d0893040144c382ef90e2c8e2e4364836581c0e06f402b7220e8282c10050e388e3a471da1b181b1e06c9036281c541bfc08274e928bbe8200ad6206b548c2e06070d5fd0818055202b1237ed0dfc86c606c7836980e0a235a436f011c4111cc4e20802848442e0a19250c349eac060f82e9d18bc055102b1237ed0dfc86c606c781b141b6c0dbe039301b481c0c0e1b038a83958195e8bbe514e8261c0892318644972209d0aea0aee272305c1438e238ed0d8c06c90362838bc1bfc336820bb0401424221705185c060505d3ad5b0104e86c546c72c5d90d8c0d8f048b837ec1b4e070602b1222bdab041005133634eb4f05a10a01c5e8719436301b241bf60e0e02b122b582bd4d5290d8a8d8e43642365d0d8c0d8f036481b301b7606f2070d01c701c8c06f607278389c416a8abf1a928d2988b9410050908864959e921580157e350e438821c450e2486c606c781b241b7606f2038e0369c0dec0706072d01b701c9e35250413a20dc083408360282a316c18bc06440657a64140cd88b6f0f562c4e0497410050c92884e02130d3ac143c863a1159032bd0c348658060d33fa8483a121411de089b04a7a8cbd1a3c8674033b035781afcc70a080084014483a170568b286c60368836ec0de40702070d01c500e380e461a530209d0840042504270109869b434eb05d3a181469d2848504778226c129ea32f468f219d00cec0680033ab149863b08d50f05c241d0b82861a460d0307c174e8c5e0323218d0463809164497810f846a2865867d5090742e022d980b740b6702da08d390cb034ae030d2c5951834190544978175018bc0916481522ef90c8c868943452345908dc087a04bb018d00ce806760677833dc0d000686034a81ad80d6a0d66020ca22ed09c0a5fa05cd25c9c09d2179a0b828c2e030282bdd174e8e0e4f05a1b2438cc10050b828414041b81068106c050543128316c18bc064405d3a6414177e061a45ff8d23d0b7405b41a3fa19d00d182e1c4629064942dc88ddc46be05b11a2f8d1fd0ce80d5e1a3d22ded098a124c4f05a198862a41c62120e8689048b2236816acc51a120e85c0434001a180d180d5e035a01ad85c380b7b52fd024592054868a468b2113008f206760677822ed0900869806b302c3813ae8b9a44df05da8200223bc113631a504a7ac54440bc10050b8286484324a36981b6c0dbe06e301bd40e0a0e2f03930d0dd17fe0c2e030283038174ea35a51a6232bd18ec1e0b449782d980cc4099b0413a1068106c3138436f2363c1c8ece1e080284844324ad0291c748d8f036901b781bcc0e06070d8395868320827421001094109c0426050f218e8414c0caf4330a8a7467b805a8049722bdd09440b66630f0401420a020dc083408360ab02141551fa9bb45157224bc16cc235d423c823bc815410050b828649430d27ab018340c1f0657a2e9d2d9e065803188cfe8104e8837041b236b82002100508400426050f218d067d4887a021f01164102ea33c0815219d511de136d129f33e4433a01a240d7c1e9e511031ca8483a1a000d1808bb570e0226c4678231c122d04844369038181c360e56114e824b90892095b42bab1868200a170562da8e464723a1c950d8c0d8f06cb01c401c5e071506ff8cef4174e8605062f01544177c85614e929d6d8200a2ad83c16b3640ac32217150b25e2859d8cd8c0f180f1659bdaaf15159c1ef310f90ceac1e3e8b3f3f5905c14324219250b082124509c2a37063a40560055f81c711c7486c606c781ba00ddc0710039301c541cac09ba18db0bad80f14b36945ff81814181c0ba751ad28d31195e8c76049782d980cc40646431288d7c193686be46bf219d00cec2314468f0493111de97c60b82a0e0459f8af15159c21f218a8084e163a4071c436301c401c5e336805d3a18140aa21dc70efc9eb78200a2ad83c16856244cd923a99afb34299b0080ad99fc91d08f2412110c928a36051b814700f5cb35448f2221980d8a86c64ae505c1501585ab023d2a17b0872a1b99187686c6036481bd40dc006f909b184785174e8bb602ee292f927d84790537eccf642f616ac4389217b10e224ec02d580f4643d8a2bed899c14c10e880ec703c8a3d9909f2331b42cf0c6210b82aa2808f2085ec2d584b4e090885304324acc29169c0744076381e4509f20516198da16782bfecc6a547c1faa080295f010d30a499634e31e547e3a105058122a280413a1ea5156e0456061304a489d84100509088530596ba233c08d404920493012300ea484f9028b0cbe80ec0abaf0affb2f9859f9fe88af80b56951a60ebe509c21c71434c21e518f2a1b184314ac09043d01ba00ddc06864687a1d51117689ba033a033bc184c08961378813c90d3c1e0c43ab2293c098a047a029ca147989dc14c164063237059d8c98065748540027c827b80f14ad5a54698af15658e95f01604b1e58200a17051e3ea6c4059f84440573a05500ce004ab51e2c856158f88827994b0ca680a60845816ad2a34c15f42bc558a8087c84270a8dc038e238e9426c86c606c78383c0e200726070b01c541cac310a078b298ed1a1e8cef03580ca401e3eb10b4af90530428b0838141f64792167e2d5a546982be864c895f00200219210c92a1a610f28c795431484021604821e80d0c8d0e4687a22ed0ce806760677833f80d12068e035f034680d3c04505161a8ae40b5005aa029ca326d14760662193483c790f14a138461301c71628e5fe20a60851610a503d3d49f6a77e0a608f1f43f1214590a54100509088530421c010e4087408760399213e40a2c3239459f81d05434c15f010c52a499634e06864687239fd0ce806760344834680a60864958f2ab0244586a138439aa16a00e38aa19551521b1814bc0c0e318720e05469a11a8242214c10c928a37051d01ce80f1884f9028b011604ae486c6036281bb80e2011e41911a2cdc0b3c256e1efd2d5a546983ded643a20ef494eb10f8200a2cfc1efc95f018f2a1050581208274aaa87a4859f8c3951c8c8e474392a1b181b1e0d9603628383c0e200e1606ff82cfc3f128c5f02a831ee8533014d023f29369035f21b050ce80cf603430345d758c1c182bcc22fd08c0844e044d021e8087c40c263d24ab6156c041a041bb11d8583810050ac28b26455b95758200a154033801575164d04004483a86984314881743432343908f20674033b01a240d1c06be068d0b870122ca2b902da0225d197c14c10a7c0a7e029d317d82e023ffc0bc0183a629ac5260c908b67064da8d390d7c844c033a01a0045dc12110a6086484324a12880b68092e45bda291c453a05aa11bc0caf8298217050a580c2612f3a5b95099805520e92a1df837aa1bd90d8c0d8f038e03939257416a45acc2dee0c90864958a6a34790cec0d7e064da198862c4a2aa030d23038195eac220242219210b7204a218a6a24b91a3c8db751b3a19d81b1e0d7e070f8326d0cc416e257ae3f1e4660787e0c9285b9056da15b9197c16c661ca4b52158e8564455b923a829829410495a230b42a2a307c0a488bd209088d8e43642c5751b1e06c9031d039680db88b76191c8c8f431d031d818b60c5e0c82b16285ab0b7b836881c081c348d460b828ba7515901c4121a0186a0c9286c5436421b180d92071c0727ad3d829823ffc1e0e8ce60f11156e195f136d0ceb058143e30a66029a2b9a847b094f820028b0c43de7b8e102e887a11770c5b5a7f04004483a339c0d120817448b21130087c08bb449ba78b0340c1a641a6e09f60a0d0484448b81285115e0ad70af5268e0b3a25e2838820fe82bf07e6851f091682a02ece82002241d0d7c8d7f4360a19d019de0cf60340033b81a2e08bf4921011815d74245a269e1926268e3117188522e9d1c8eabae4d5b0649438821b180e040e46144f04d30647445e10abc17050ac88ac742a892a4853dabac82982289c191ca0a6191f04014aa901820255a85500ce008b3575bc16782be0a48208aa2bde0d7c8d7f4360a19d019de0cf60343033b928d42bfd2bec1001120e9689048b216f9112e13521abd1ea80f1530d41873210d40e600b3b5c2f0b3b61c50530462f81454647c1001120eb0dd421b021b97e2414c151922826186aa14582b66286049bb1322876dae1582002241d0c9084650233023fd1676c0360a4424de0800af4a040ba1cc01db68aff40dd13760805aa3049a0c1001120e85c0577da2fbc61288a8e02a4039d80e78075a03dc01f380fa207d603eca54981f2e8511057d8bb40504c30980f73812095aa4917303cd213d02cec87a546af2357d60e00674033b03d790d1206a50477024590b58087e0ad1042c057f8bb3848e8be8a120e864857a48c17d0a300519073781ce41d5c07c847bd22bec167c05111835a10b010b420344673a19d50ce80676069d835dc0d24069c095fa13d409e8079847a3ac1c01eb6b0630263011e8283414c1144c098f08108a15d7d44564d09e80f47583083d6d4c7686380c83217c8637887b8643414c1144ca41660b68e8e5f630cef0677203482002241d0c90b03645a3816940e840761032501fd92c240fc64a93888110a220d5e46afa1ac10d628674033b033bc0cf20ce7035281ae01a1e0d06101a012093dce303a443d922582e023ffc0ad292430ad13029450f814d40a22076c03ff03a68257607e8474d82cec5e94203453ad05c043242c05d187c0c3f03a501da4170e0b8e03ff23f392a5a8afb059f019d02e5a8ce7101a28bf82002241d0c90b00b4232811980ebcaebd0240a2bec0d0c967d1a1f04004483abed5086a0436043703a691cfc9585057dafff8321217586434100509088530457f8941048e811e417e2822f909ea04f4073321cd1408eafad5781230980e388e3a42a0829ec144c06c606c781cd90e02070503880366c0dbc047a031c015985fa48b6602bc22bd95f9e8ab708ff81578115c0b1b0413a554c49742df91abc8674364904014242215e115ec8ab704570209d125c8472022304a192da8648822f21a010d048d06433a033bc0cf20d0f03588120916fe8b7e45ab82cbc165cbe2e5f4c0b3b170c039fc15fe2ece123a047917d14811d0e388e3b436301b249b0c4084512043721676be260b8086b2146a2f8b82982145042f62047061da87110e208e264b5601b181b2c06e40379038d84064a55f43788839451520524027e015890b1c281a1a9c0b0620c505c043242216810b620344673a19d519dc8678433a019d819de0679034801a541a6c06b606bb81a880d580d7f034d01aa0160c2f4a073f81fa15244857c045b82be81174247417b08326d0c6c0b670643216610bc4156a0b808fff032c0bd55189e0a3f03212321d0bc2063805eda27dd48dc14c10a28217b1023830e91876879c4c82a2ffc0a4205d4498d0afb5193040042e0219211ffe0e5e03a703b9c1df40eff03c20201c0b8a05c80787a54a00ef48511057d85af85da02f1f0b3b2a4891abc8d5f4677819d00cec06a006b70351c0d7c06a5054f82f6c0aca0c874643218d819368b57032c8acf8483a19211ffe130146af2357d0d608674033b033bc0d1206be0342034fc0d4a0d6e054f82f6c190e8c86431b0326d189e0b57032c856880ad48481443f16f5927c847903fee0c3a461da1818181eaef63b900f17078d03b6c0f2007920abe858440e620751078f21e500f2ca8c91413080d05b0e28af45bf2944c948417010c90863606370326d0c4c2e6a5af086b246b32359d0ce80cef067b01a181a2c067a5d6305c143932393d0d8c06c9037901c48bbac1a1951a0343e1bf6951524590d0f5d630fff02888ffb82e0a17c80bea2e9e0c908b7f48760b7e85f381864185e061802f81eaa95c7900f859f076c859f2bbf87ff8fbe844b821ec40bc58615dfc9774413c12110a608649452d82969162c2ced0b1c96d80a6085145d4105c0431c098ed08f406424343218a40ce80b9a46a70355c0bc40b06220305b9174ba29b80a2207e148d30ba605c503eda15f6b5f64e7e2e2c45ed0469948e085f402f881c410e2287124713a1b181b1e06c90366036680dc8072a06ef01bd81bf40706036e01ba81c9e0d97171b83ed915fc2e3b04fd0b9c53dae1ece4f6a83219190e8c4e494b064947dba925c195ea29a4c82818201e6e89ba172403d395cc62e5744d3ae6282690b6910a608a5b12428b5e1190c86b2431a019d0143c86863d3504014242226b95b4884ca0413a239c0aaa083f4447015b0125ca8c0425602aec2bc412110a608a5e0f87a13c926be89a70269022b811ce0555041fa2238497413d409e80f3752d78f4e832422bec519228260b5f0b61c16fc8b7f528983219198e43f65c3607e1570ca16e415fc2138509221c711c7686c6036481c400e4c070c16bca16102d0410f9605431f85c280fb6457d8a324504c2d872ced0907456702bf84270ab5c10f881c711c748e3b438f21b181b1e06c906cb01ba00ddc0ddf0388038bc0e4c0de607030386c0e2a0720072b01b400df42d90079ba26e809ea2dd44673a33b90ce80cef0343034581afe09064241285195bc00fb755fb023681e9c8916461309bc411dc1ec20c90864942c20925c195e866203088326d4dea2da3029089aac7a74b6b50b08040142e0a85195b7009af44270a2712e92083616e002e9d0c0a0bbe514ca8a5837688501561304fc82982170517360996027e01405140e852418cf040042e0a25fc12fc0ba748ac2307c08401637040bab0247a7419251f6ea146524b832bd0c2226f507a72b68c4d881ec20b82ad9e04d7ab659132c41f6080285c14268825fc12fc0ba748ac2a29d3be41705135e84ca04cb05d24321a2e9e0802a9724304096b8248e8448020d010d1084a91ba08008d5f4358249a42be0067606778a3bc0d080d0f508305350288859d0234ca7624e963ede0b80864852428321d190c8c6e031b02e690c4c0c9b435f235fd0d8286740677833d80d0c0cee4e69090750c5216d00d0c8d0e433a019d80d120d1a048b223692f9c97f0805c59d15cfc19d019de0d5e068b035fd10445af0f824265c86e410010b808546054702a3c0a900549039e03adc1dde07ba03e703e780fa207d203eb03eb8080805c45a6f0c0e0aa6861a8657a303830d41480087c12b5563b053982982b2100fb28ce61691229980a6811f94360a33d81a2e2d2a42be113b8483a1f290bec2c7442982afe81f3490fe41450401566b01f2959aa85f6032c0b45557f40f9a459f8b24859282d0e1f2f0458166f03e5d0802ad0a07cd22cfc0aa02bbb0ce00b2202b2416a859e6079a42908241d0a60ac2a048b21a250ce80686069d835784c76053945bda3d79149e0b6611a621b180e3810fe4271090742982192509f01765430401c710d8c07260657ab0a8122c8689433a01a181abc263b05bda3d7916cc0a5b455d0b57057d82dfd2b8c25f006af224192e40120a15fe1f2a0a6087ca42fb0b26059480f9a565683e5d21fc2138546e01c710d8c07260483a14c10c908649561508cf0122c868943452345d0ce80676067b01a180d5806c1131d8166119368f5e431a01988144e22c4195f0530427d2c4c82d483ffc51a60afb0858a2dfd180c8d5f433b06b8829821610167e2c9a07cbaa34c0f349183027c07fdd023c2b385854b1f657f40f9a564a0b2407cbc2bec2b8c490a0a6084fa589b0401459f817d80aa02bbb0956a6700576415b308b9220dc106caee20a608cde1625843f963ac19210d7c1f063c2d0907448b28cf00d12867406ad83578b64413a845dc45d16394b0a848b42fbc78d41f2915fe24fb162f22bec1f2eac66024121a190ce80d570880ac65823d03d7958943c6a16f6859845ad22428807a8e812684241d2b8c25f015c82abf808c089064241233bc093011234342811c151dea33c45978313c3214b0383e54b0782984afe961dc4791623c2bec504c22fe0a608a2614dfa403d0e4c8e4f436301b240dc8071204db284e886e4241d585409164344a1a290ce806760354835780d582c2d493f049310c6c16620b128b7b4627233c847787e290b6811030d0d05304324a4e210b6077460942872643630dbb857d29209608229e814fe054202a20403d2dac0e4f4394a1b240d9806c806dd04a7149a487c45764877249f694560b80898e45e31ecf846d22638483a21e808dc09064343234391a1e8674033b033bc0d120d1a0341022ed1136899211b40b560483288e02c54241d0c908ce7433aa33b90ce80676067781a000d0c0d5e06bb81a601a2c0d7f04832943c11b40b7b448b216a8161e052a044d8326d0c849369445da3318137e276e10f47ab63dce8afb504d0afa044f087fc45fc3c7915f62bcc43c901e50519280d208008907457d8aefd08ca0ea654178906878f21e480f2807510b088a09c3c4c59d04be0ae220c9286123f41053050f9215015cec14c10a2a0c5f12bea323d0a7ca35a0a6084fa10f8929c82cf076086c7871584572a198200a19250aa025d302b0a67002b800caf455b045c90c221eaa441ba6ad889d897c1505437ed2a2a4a8e573214c2414486e613dc04f8572d2afc120f05c04324217e817ec05fc52a50ab60af50d16222907264727a1b180d9206e40389213e830415718288aa0a836301b240e200e3b25a705c14324aadbd0c3c0622062301f814d1c2b73471da1b240e482a0a42888287c0c8c3ffa2760176507ad297883d1410050b82ab5744b7812e00972078603bca9a38117e8460444b021dc56b40edf52f101dc5276096103c1906e4546d06e68304027392e8a5d96080285c155a021528152c07d007d7ab4d82b0a37ed51b437fa4d1c08bf42302225810ee1a76430403cd952a0a5e21477a1e9916cc886209088649558eaaae4565a85a605a702d3c0e880fea1584aa8290a222a16050f83fb90fd4aa28059fa56990f8884e151b82af4438e238ed0e3c8e97036301b241b2c0710039301b980dc206fa559f2b0c109c21c711c7486c606c781bd40e4c0de6158901cf9586c1005090888cf0234011a5555ca8c43c741d101d8e2a310f2308bf42302225810ee2a2a430401e794bc407a946130a8ac9d8435dd222e35ea0d008d06433a019e40d1206b105bfa5c7c5bf4abad55d8876608f20a8290a200a1f14df0f67955caa6883ca01e484270a8dc038e21b180e20072615708772150547e303e20268e045fa11811e3e84005493235791abe8674033b01a240cfc29500bae054452e9c5cfa0802848442dc810e00874091a048f8259854148510050f814441cdc8e9b43992843452780e6743a0a9a3852a0a33d524d040142422233c08d004690493884e10e388e3a43630363c0dea072606f3014c10c92aa0a450f814440a200eda43ab29230195e8a5b031d0a1b82002241d0908aa851536a249c1d7ca826045fa118128261242044b021ec0ea88817461304ec1112e071c448b21b1851de8701038282d9910cc1001080289074242210e410ec0e7f5413022fd08c094130921021ec0e6a8817461304ec1112e071c448b21b1851de870505b30af6953503f1c54d03c7a0800a997120f2a49152ca287d505410050b82855002b122ad8156e11ff05d3a209d107e8605058f0bbe82422192554128a36051b828e815fe2a2307bdaa098117e889615110a8641ef694130f4905c04324230f8187e0f8e05c382e3852342a3303ff22bfd51ec2cfd2bec91d023c829bf107023f39167e0fda42d48942c53be1eb224a2911724a9053047dd81f280a2807bc07dd2a1189488af6861da521056f41b1544aa86c6060f81c7061d49a38117e8460444b021dc543207a452f101e650c1063de184c04f24b080c3a8340234190ce806790358973d950783efd504c14c119cc077803e50a3082b8c561e080085c054ec212d0096a04b60203017200ef0890754ef02bfc48e829bf03bd2a098248408bf54f40a4892cec8cef06af235181a9e0d5a033a01568160c06890b4482459128c1666120e85a905bfa35790ce80689048b2226c0ee0a17b2761160a14b801de91dbc858110f8a9bd94eb299a82c0a14a94db02bfc48e811e414e52a6f44bdc263b03d8a408442f616ac2d5b29bf03ce29a3852a0a5e21477a3d3d16cc13b0492aa545438e485ed09c45ab1240c5d950e388e3b436301b240e2006e6337304004483aa098248a12420a09822fd08c0887b040ba1080112e09165477a2d9808028aff123a04790104e9255438821b180dc8071c04db24ec012f63cba0800890754c62a098248408bf4230221ec102e8897048b21a250ce80d5e2ced268e045fa1181112c087707db210010a60a972057f03cdd4270a95052f1021e80e38868947a72205d0d8c06740613088d52dbe8510029607b094a60fb6923b0adf8483a87fc317688bf421f0873d120e86484344a1a291a2ea8ef433a019d819ec04a6034a8357819fe0698036082dfd52ac0c9b4966832d8270c19210b6a066603329698879f2a5143d54241d08c0a94a22350afe48510afe030424288200222fd08c08897043d0817910b897890d008681433a019d83d4e8696256b04f90edd05304324a317c4e9e064644d7a18e8142e416e0b04855e0a2091de0a2011e90f6904f90f1d176c0a05040042412241908dc11d7440ba13d4108e5c9216fe8b7e42d502d5919e434580d60888e16fe8b7e42daa8ff86772404d116c2ebc4fdc1450298410010802853042412241908f008d6040ba291812f404140b4621b180d8a0ddf0413a13f0099005014cfa09af84c7a89a87ada263d43ac3178135e8996174f05b624991962080305c1471d28aa81b1e0ba746f3232d83432343d0ce80cef035f01ac023f25cf60a203c5a0d128d17433a033d81abc06c108fc8b7e826481840135e952e3dcb06e4491a86e682982291812f4139a0c928caf42d724c5872321c910d8c06c90393038ed2574391d259c14160bc42e6a15f615c6248b25d42d5b0674067781a240d7c06b0441d0601029084e18673a33b90ce80cef06af034581afe883a0a221f862a2a1b92157615ea1aee8d7a46bda19d019de0cf6034481ac00d1028af48a828b0827a8f378298214b808a85b36515c2dfa16fea204066f01db0b07c1158115c93a218cc06320c1905c14324a31dc179e0caf524ba30381cac9483186d05ae060715608ba3840184c704ee943e82cf80a221593427a813d00f308f47542b898050b828649437221b990d8c06c9037701c401c5e0e3b05d3a40e10c20263a461b2303c0ae40caf463b85ec83932393d0d8c06c9037201b2009b491e41eef25b614392a0fd3d04a0fc18be2820140b2a19550ae28600fb906864687a19d019de06be035825aa941f8317c502ca857142d22cfc2b6611d81070216044b4c9646509686c60388274b829821925097c060604d7a1b990d920e3b061b230980c22155f2ee7040142e0a1b9009b489af441b817700bbc04be13c628378bb005d1040bc1c991c9e86c6036481b901c8c071213a789af82002241d505c8465023303a990ebc848048ac924587df839ec1f760fb6479ba44ec4d1c4916248a86804683219d00cf20689035f2509859b8323d1c8c87254363036580e200dce026d256cd3a5c1705501a04da4372237390d8c0d96038801c953a6456cc501286c613d027e18200a12110a6085c14324a1b141b6c06f50388038bc2d480ba7463b091e91c8e872546c7836580da406de072b03738135e88370413a213c084c05ec4b7f21439183c053a029e0296809fc0caf52e9824b912f40b5f256d040142e0a19250dc80df6038501c701c8c072a04d7a1919191e8837063b018e8166e0ba74657a1c450e248e264713a363c0d920d960366037780dec06dc037501c241b2e0b070413a109812f4249704dd02ab84f4427a70593a32f81876918309bd89ebd44088fc649b80f3b875d03efc1cf6077807dd83ed91e9ca617282704844298213f811cc18c20a190530429616168483a1921145e051a062f819254f1a86c60372039180e5409af4323225d80c740caf44bd09dfd09ea1e620e209dea0a608649436881c081c8c072a0323218e8195e85ae12e9a29380892558212f4249713bd8798842785ec8a8e0f7a82e0a9dc4174e862e13b121c951b2c0dce04bf89af863b09db818be191a08028e464392a1b181b2c06c50717837383c1684da44d7a2ae9264414c10b8286494647a9d3c0c8c89af431d031d80dca8caf45d3a363c0a480604038a83958177c858c259105c1462f825fc25b8191a0ef007ca073d83ddc1f7e0fbb03ee03ae812be262f459b896d9399429980a680a6e0537847e526d206be4360a19d019ec0686068ba163820a88179389a1b151b1c86c606c7836780dc8071c06ef097a04e48842c101a29978872c1005227625ee1347098ec0f60a474530f898c01e6e8f4e4805a98e9131e042504d7a20dc21a499e44d52a5e8457d81c711c748e3b47db21b181b1e06c9037401bb81bbe0e2f06f301c541cac06e6038601c904d5825c3079ba26e809ea26da137a83d394d9e851a184c26f103d821441377414c1131e052c09e10907531da1a191a1c8d0f433a019d819de0689035701a080d3c06b01254014e5149e0529027922459112c7b7e0c9291f9435f219d018be2497034301919195ea63b031d07b08200a9ae0135e88370413a213c4d8c07b0428826c482e0a782c86d414a04c76868646872343d0ce80676067781ab80d3c06b0125405398200a170509a2084e0413a5d24106c26ad05d3a265809f892560c0a5c560858851a0f60852826d326a0501a2339d19dc86740677835781a2c0d7f4bd30530489d897b84c7607b0534383cdd09ea1674134709788117e8f4e444b0413d131e052c0b67071c8340234190ce80679034481af80d62888a080285c1481c238ed0d9206e60923a25e8135e884e04cb05d24174e86062e3d040042be0985c4cae265e101a044ec4c6025ee07a7297310dc886e6436301b240ddc0e3b130f83cdd4c748896045fa11790a6a04824483211e52fdc339d19dc86740677835781a2c0d7f4c21042c089d897b84c600f4e531d81ec1131e264413260987c79bc25e8135e86e4437321b180d9206ee071da63a820021005112c0425045fa209d0a6a04140b7a1226828820fd931a030980b828c3644f321818a99c14c10c928a5e06131543827a25e48888095f525b410a642be039191c8e872543630363c1b2c06e803770377c1bcc0dce4c3d12454bc70b3b13070985c427c842c12f2098007a741a011a0c8674033c81a240d7c06b1057f088387db429bc0a6a04f5027a097b81e6e8f4e49bb210b00904847a03d82263c12f426be184c0c364b1b85900b2bc42ac372420b840bc17011ffe05ee42e10bde82302490810f656be08820520126f089b129f0686488b8d0f83432343d0ce80cef0344a22588fca22282be16ad861304f0857d884e07db4944015fc3eda08008460445fa21e90f7c18e850d41005106e041a09d106804683219d00cf206be069f132e888f05c182d703168f82c12110a60853a2aff091642d605688200a170509b489b64264813208fdc323d191c8bd6249b06080200a121115fc22e5109c296b84822a1f102240223c125c922e48dd0580490106804683219d00cf206be03589679830402bf8482284480447a43888fc8192116fe969916fd040142e0a96010d8c0710095184d051c8e872546c7836581c2c0e3706e7026d921e805dc0413a1831083c0aa7213f0401484884a8c25b41341461b2391d0e4aa55446c783658154c062e038a83738177c90f423f50e4612afa3168647c948d2b4c7eb10f78a572436301c403f0e871e46cb01b840df447861b7e0def23c305644553a4ec824221925146e051c065325478324a9569193e065203c8a956c4a9a0c3b461d295707dd417050dc80e3626d9251b400911e41f7525565296a47900f787eb23f58a5310f1905c1484e22e9d0e4a85e906cb0373826d41c711c7686c6036481c400e4294aa080285c143de294b03f0e8c3a438821c450d8c0d8f06fd839180dec072202b222b1d191c8aa702f40209d10ac042a4a391332062f884f92a34323e0f187eb23e729f9f0f7905c1437301c9009b48c8e497782f5831f41b151b2e86c6036601c701c8c0e2725d9050c0c7d06c640330d172d8f0530427c21ea82ac2363c6fbc4a71283c17902ad42dfd16fc8b5724e10afb2827090744832120911b4453215f62508282706b1441d12a916ff24fb1282093d10bac36d90db88dba436301b240d98071c038901ca4b56c1b212c0044b20d9096002d450fff04eba93884ed41b510dac86c6036601b140e4c0e3e0807a2618200a2b1d255e8ab720050401484b04848200a17050a940a960ac50a560c1d06484673a33b90ce80cef069d8356c1abc0d7706bf8321d190c862603140326d44840cc716f70530453f8403d30f4139a0a608a7a0807a55bc278420dc413c19d118a412f04e3c1925495c8caf471d230381b1e0e0615b5064846a70355c0d7c0598464da3138583410010b808686034801a54120c89c7441782ebc25e4849c324c1be944e68d9605ef81c7909c414840a400b5b3d5305c04324217080c6a0c9b4f8ba1af91afe86c1433a033bc19ec0686067715f5829823039167c17050c92a1245246032bd49120ba744bf83178503c14c10a480c5b140d05b9031c891e918be16821af6a482467b06888fc51f259238214691ce88e2c48e016ad439325b251ca414c119cc0bee0c8d11e91edd070251d28e0686cba44b10d980e2702e0a17c51bfc10050908853042e0a19250e388e3a438f21b181b1e0d96036281b381b6c06e8038281c400e4c06ec037d0209d125c89bb080789141183e061105d3a32bd097c5466080285304324a911914fc053a0293032bd451e8b6f31fd048442982170509cc84be08fb02e9d15740af744ad012a812ae0545426a88578200a12110a608c26121521c710d8c06c506db01bb8104e892e422a81320af1430dd0be25bbe0a60a411453d029fc201ea3a24393239391c9e8729461301b181b1e06c9036605c141bae0dde0364036e809d0a3b708fb09e6920208e394706861c461da1b180e248c2602fa0375c0d921905437521eb8200a14c10b828649438e238e90d8c0d8f0362836d80dd006ee037e01c140e200726036f01bb01bee0e06072b08ebc477a23cc461308f6409d0897b025f047d8104e8ba74ba6227990be20a76052f06538195e8adf4330a65ad163e2abe090885304324a14e80a4a052604f3224b9195e84c8026482dbc15762bde080285c14324a26ec45b6930404e7232bd12f604be030882dbc104e8ba7455d0af78200a8edc137622db44e721154a994100509088530422b022b8104e892e44bda2ce8200a14c10a780a7e04e7a13a11376897b08fb03098b7cc1b181b1e0e3a471d100f51bf21ca113768d961bad071043892389d0d8c06c9036601b500db80d9747090e4f4394a1b240d9806c806dd2384838801c98201e8e0e0e388e3e436301b300d8a0db6036b05a910bac17050c388c3b45e7017d05d3c14c114fe61f20a60a2bb0c930c5b0a050c5b195f0662193704004483a24bc0942a35d42d408c510ce80ce703448205d11ec245a0a0a8bbe437a23658717419251b6e8dba46c781b301cb4072903360caf82d504d285bdc24bc111c15c1467504844324a36d80e4c234c5145892e850f21c691b2c37ba0b7205b102248adf820028d1c324419250e4c072c0657a18e8f7a48cf146868c9b446f9e3382002192146548b670220078cc64dc54a46af4241d461c19220800890745bda35790ce80ce7034488cbd102e889f122d105816f7231f120f0bbf17350c5e0a0b0aee02bb066c8483a192116ce05b4064da1af90d828674067b01a301a2e88020d12068e04a789168344a1a290ce8067606af01b1016f68cce249909074324235780d840b7b432e02d9c0b6843e63e1c245a0908853042e0a192542709f2d038e238e91c7686c606c781b240e200e56039202e9d18bc0646431d032bd0a48229d0c61054582982192517be0c76109c21c710e3c86c606cb01c980e5806fa0657a296c45c215161b6ca25b436302f7d09dc12110a60853a0523819b116de24ba09088530438e238e90d8c0d8f06db01ba00dd8092e44dd814944e7c1490bba414942744375d0dd886c606c781c401c74224b460f861c914f092e862d86468483a2ded0b680b67048b24b3411be0440126f0671066f8caf8483a251c094a094e11240b7b868381a18abb417050c9286050607156d8308818e83d5897ee0cd90649438e25c510d8c0c5b318709074359235990ce80cef069d8345884c432bd181c0c5b02d806618c829eaa8200a155808342b7e0908864942dc812800cc016c60a608a464515064946df01c9812b68b6f195f2280109c2892d0c388be60388264150d8c0c5b03790a0682e0a1c711c7486c606c781c401bcc1e0f174f05c14324a2e9d3d54955c0e250def437d21b181b2c0710038f224b8359235991ace86740677833d80d0c0d16033d16c7848b2148016ac24de209a8c3a4388241a40d8c06d442eb0db6436e21b180d92071c0389224b82e0a1b151b2e86c6036601c701c4e0ba745f30181461dc170542708be6174f09074324216e816ac05aa09ca09168483a192119368b5b4332024d829cc19d81a1c120a09322d6e11de7e222158343a16ac08da162d0400434001a18117e8847090506760ceb0c8f507e0c8e8673a33b90ce80cef06af035fc16fea20a16fd06be0358222286bf82dfd16fc8907432422d9c0b68451e120e849a049b09c782b30af6861312938483a339d19dc8674067781a001a2c0460488d88bf8483a192123f2599a19de546e120e90c80c9111f905bfa47e422962dfa120e864845a3816905bd424dc48b41a0127dc5fd610fc05ac0ad306c543642365d0d8c06c90366039181c9e0e27416b15571bf70d974811215082260817902885c086af2878c358426ec982484943e720c3a481c251449c241a010d04867406778339c1a1e862a174e8605062f0bbe8f798855d0da886d6436301b300e200726071f121590e8247903c941820e66487383c94113848b4870c43888710436301b90420e09b643f2225d82eca86ea42fa43960e388e3b436301b240e2006e604db2491c12ec04e11e7d21b503f723c3c0ffc57f20a6085c04324285c90b980c3f031083a5c1dac0f8e07ed257c0434c219f428b07948483a339d19dc8674067781a181a2c859e0f28a18a43432343d0ce80cef034481a08431686c543642365d0d8c06c9036601c701c9e0e27090a8841c7e7447910c341001120c8482423712258343219d01a6e217c03db285ec23d296ac037221b18abbc11e8507c1c711c7686c6036481c400dcc85ce0802a15e090911e4427d090749b4847e50d7c86c1433a033d80d0c0d1710b1a3bdd120c848244778236848b41001120e89064241211e4b7bc5b70118e88c642290229821ea209e093811d2080284844b6e0482c118e88c64f7b092e8362a1b210d8c06c9038e0393c90ac84f4428c91e4509e06c59015843950d8c0726090aa38ed0d9206e60f9f10dc838821b180e3884e2080293260b830c3a4fa10c3b8200a17050e388e3b436301b240d8a071006ff01591158e855102a902e9d0ab8209e18749044187720de0c932118061da1c711c7690cf036301b242e0a0726039220b5873fa8451210a060506070641461d430ed2ad4871c486782af80d8c07050af505304bb2a1820148c0e3a492489cf82d482bec2d122dea08008907443781d011cfc9eeb1ccd0726416b047a090520e80b8305c14362a365d3dbc86c6036601c701c8c0e27061d2323d41cc323a0b828c8f4647282e11bfc86c9071d830e918768bcf2bc70401486e226d912fc0856104f0649506921c410e2486c6036481c701c8c0e4f061d230ed191e8c8e465d107782e0a82cd0d8c07261062a1c910e4a86c906cb038ec1bfe435a0ac890d2158f0c8f4647242484170935618750fff03fe01d201d9e0f0603e203fbc2bf81fb20b82856450560ac782e0a82a8324c17051bf60e4602b222b1d191e8c8e45dd017a85d3c323d191c8c5e062d90a082e0a19250c740c762155053047ff881d80ff80748076781da01e0c07c403ea03f981fde0ffb48fca4da4167e06be4360a19d019ec0686068b880d00a2a0fff08e92241915f608d603f32317c0aa00c8f47232391d0d8c0d8f070783858997c56cc406486c6038804a8cfc4c81ad0e780eb703dd03e780fb28b3f078d214c12b6605163fa1090743242812d145c051a07bf81f21167e204f0fc607ce418748c3b49c222ffc1c8c86c6038801c98242a103807bd21e6110fe1ee7496189c682f082f18507414c108581fd0428b0f179022a3e180fe01fae1fed0c3a4fa20c3b82002241d40768465023301da423f286be433a01a18240c7fd108582026074d03c3c0ffc1369020022168ffac10050dc80dfb026d21591158e8856245f06c546cba1b180d980e2721cb0649459f8804d0e880ec7064f87fdc18748c3b500a880650d8c20040f2306c5038804271253a7e260a6085160f2305304324a7eb50e740759032807fdc401485160f19078c461d230ed400886c603629fbd8200a17050dc80dfb071b026d909b492ad0563a17700bd208560813060c838e255a4fcfc216c40bc1005090885304feb2233c08d409260493812301db48b3f028a819250b721f39061d230ed27088e464723a1b181b1e07100393038581c36121509c601649197c16ca3f788e9707c703fa80ffc8b3f3f8f1f39061d24e111c8c87254363036580e200dff255d0530428a87ce418748530428a8476027088e46436301c40fc3c121123f29369035f21b050ce80cf6034001a181a2e1fa5424a012541d368b3f0fc607ce418749384472321b180e200726209b04004483a7e65086c086e11771609195f071c471da1b180d92071006ff1f898fc5a7e301e1e04004483a14c109048906428903dbd08f008ee0b6b8817828a85308fbc223bc241448c4200c16d02cd430e921388e46439221c950d8c06c906cb01c980dc006f906ff84ab9253811e1209b0907448b224bc3ecc8fee459f87d8018749332084e239190e4a86c606cb01b141bfe12ae48f207918324a7d15167e1f49432807d751c7686c903921322861d230ed2664109c47232391d0e4a86c606c7836580d8a0e3706e7037fc3e98078c4cdc9f2e82e0a15400c0a6b663e720c3a49c2255e472343c3cf9b4303c0c0c6416181c0605320b11e4026d226d9080285c144bf025fc8f94421425b490cf2e0b04004483a1209120c88d7024c0205d108e22ee25d618320b8287264727a1b180d92071c0389041f461dc1001120e8d7746bda19d019ec0ce7034481a20122c890642412235c912c31b85cd41921193686be433a035d81aee0c57190f0b3f214d061209e105b416f70c864643a3138f8342e691acc8cef06bf818d864dc3038330c17010c908c864643a18a0189c0b9a4359235990ce80cef06af035fc21d62dee110e0451104f06110cd90db6486801b711b7486c9036601c480e527b9a0b52087f057d857d015f64916207648560dd006ee2aa9090745bda16d0122c843e117706c546cba1b180d98071c0713840ec61dc18a0190e8d7746bda19d019ec0ce703449ea182f28c8682e027ad90ce8068606bb85cb417348d6646b3a33bc19ec7ae6120e86754677219d819de0698068b024591136052a09dd0d16033d15e98ebb9e9482e02339c0d1206b20af4a2e690d10972d467b0d7b82371379857f0184430d45c1c2e0c5a405bdc7a80483c241d0d120d2f048b214a81136276e0d1057a60d121097032421af81b0e0cce193704750905048442dc82b690adc893f0b630c3b438e238e91c76871e43630363c0d920d960362836d81bbe0710071781c980da40daf0371037981c0c0e1b038a839581bfc070c039201be80ac48561421601005090885c14e8d075903ccc88cf023481230140c85014dda02eec15be84c4443304498200a12110a6085c14324a3ffc0b72082748f204a700840084e02d0a78383c2084fc4f0582e9d0ba80c5e032322ef90a12063a04bb01515195e86580330a24ec125c84a209c9078c114ce075103c901e501e3e8edb078b81cc40f200f1a03c4a787d0ce8069506b7818082442271e1afe881746778cee83a881e480f280edb3c5706761a350f1f478b81cc40f200f1a03c4a787d0ce8068604832236808dc40aa08008907467381a240d7c0817448b247e410f47826080085c04547815240f7007ce20c51e0d462f0a068e6a848482621ce1861304f1860f831d82f6419210b72092f05ab0148011be0449049ba55811a3485b1433b019601abe0c9b45b38b7b8200a206810361dd0061da38e91b1e0e060eb2010050a6086494ee8030ed0e388e3a471da1c790d8c0d8f0364836581bbe07100393037981c360dfe037d074940ac4841a041b055810a028505427e26ed119761388452d8caf8298216e419cc100f439321b181bf60e17384705110f2d04014ec3a20683b36100f061da1c711c748e3b438f21b181b1e06c906cb0377c0e200de607030386c0e2a0dfe038601be80802853042e0a19250b720ab60e9282e9d177c8c5e031881684195e8564420d020d82ac085014dda213f114b64e220b8287264727a1b180d920702070d01c500e380712061ba17a0174e898705df22b9c09088ada42b7224fcdda410050a609d7746730403d0e4c8e4f436301b240de40dfb070b81b200e241d430eb608278200a30ed0e388e3a43630363c0d8a071006f3075b0156e209e0802848442e0a233c08d20501450322eec952414c10a820542053b014480a280515061da1c711c748e3b43630363c0d9206c5036c836d81b7c0ddf038801c840e4c072c06f3038181c3607150390037f80e180752027e07094ea0410050b72084f38ef040142422209d3a569d384447024b9376874820b82864942dc855812ad48cbb0657a319d0c220b9b0e11a2b9818f619b2080285c14e9281411177c08363a43040142e0a261c106e1b33174f0401456d22b7d0834056242ba1ceb8200a12110a6085c142dc825bc09740750040d810400b9c1ce142a08150814ec0512028a014541876871c471d238ed0d8c0d8f036481b641b6c0dbe0369036bc1bcc0e06070d81c800da00dfe0386073a408e8092e428226ed015b48adf4224a229838468ae6047d895b824227391127c05b00633850482dc82b7d088871e209089cd2436301c98201e0c3b471d2363c1b5e0de607030140508e8849e049f1560829821bc80e380e3f0281271b061dc10050a6085c1427c029183980896f025c83bf80f040f0e0d5f84e682422192537421bb10e5ba1698169e07d007f5993f8200a170538641c8f454b02a5c0eb807d80207069d938b00445022406d78392e86c603930403c2eca8e3a471da363c0d920daf07030386c0da00dfe0dde8158910ce847436cf053042dc81c081c34071c056d25d950ce416c6080284844298216e438ac88cf023483b5c1034048c0e2c071d90a840514028a86a812eca8445071da1b240da00dfe03860219c0b4215920a608a064280a130812f41c6a436301c701c7e17654673019c8633c17050e20072605d3a403c2eca9237071d238ed1b1e06c907030386c0da01bb4056fa2ad8088a6d5a0de49abd1bcd04014298217050c929c3a0bb2a150832688622031206fc0388c86f24df721b18111e54c208029c3e428121304104e84744362a1b186d7417050c92862203120a068200a1c711c7486c606c781b140dd816fb104f040142982207c0822040c0e11215080a2a1765471da1b241bfc070c02dc82adc0b4215860a609beb0bb2a30dd19cc0a7a02a2019c83826100f439321b181bf60ab70cbb056182e0a19250c4406240df8070251c0e9bf303648379c50341005090885b90cf921bc91bcc8de743630363c0d920db606df01bf80e1c092e42d882b69156e045502ba81589084c256e1c0e86c9036c04748224067c90de49a0c436306e88242217050c92871c471d238ed0e3c86c606c781b241b2c06c506db01ba01bbe0705038801c981b5e06ec06f3038181c360dfe037d06f2d0c4406240503211d10890093e15bf040142982403c3770853c055b81589084a04844c80863d515ee84480255092e8324a16e40adc8ada42241bb282982151532c80ab732c3064942dc832ec2d8c17050c9285b902ff02ff80caa0c9e0b54238e91b1e06ec07030386c139e8ada422405b18200a12110b82864942c206e150ba20bfb02ff02ff80caa0ece0b5421c711c7486c606c781b141b6c070503760273d111e04480413a24b9156e04550af5040142e0a6b55088a088f022406b5c36aa8a96054b81f6008221b5e0dbaa37ed325037fa0ac485614db321b180e4c100f0bb2a38e91c768d8f0364837981c0c06d036c7097a0a0b0d9e037901c0810ce8ada44bd02c68163614160a608542028a05d951c7686c90368037f810ce158a0a609b2142a08150814ec05140bb2a1c711c748e3b43630363c0d9206c506db036f80e200e2f039301c541cac06d006ff05dd0321c07950200a17050c928caf45d3a6cc9103e0867055b05628200a1211104e892e4200a1925183c055c02b121098084a084e04ada19a02f6435381aae0b060b3505c14324a6c650c440624076b867ec0d8a67e6080284844324a6b950e388e3a438f21b181b1e0d960362836d81b8c06e8038281c401c5e07260376037981cac06e1037d0403c2ee80caf4d7d8209d125c99d8329504014242217050b7208cf02348207c123c05014261025e8174e8c1e04b3014c10c9285454ab3819a414b604ce055b05ec8bb2a30dd201e87264727a1ca10d8c06c906cb0375c0e240dd632030ba742f4056183e803facca2c12110a6086494d65216981d8e07d007f585d8919cc054233e104014242269d8350688cf023483b5c1034081f0d5006ae51bae86ec43630363c0e4c0e3a324904e8426106ac10d8c06f2038e02819186e8632320b05c1437401c400e4c197705d3a403c186e9763491b838e91b1e0ab606f3015851634281a0a6085c142a0815080a281765438e238e91c768e3e43630363c0d9206cc037401c400dd806d006ff01b58139e84e844dda1308174e8ab602b12219d114e118a080285304d28869bd0a841765438e238e90d8c0d8f036281bb02e0c209e080285c1454b81f603172956a4a8907028200a699009d084c10413a1b150d9086c6036481c700dd466e2080285c14324a375d0dd88dda43630363c0d9206c50393038e81bce08274bb2a239c0982100f431105058200a104434601a3c0c9a05d951c749249029821c710d8c06c506db01ba00e0a0710039301cb0201e19bd429e19d482982150814ec17654b5101c711c7486c606c781ba00e2006ec33bf053042e0a19250c4406240d0ca150814ec1765438e238e91c7686c606c781b240dd006ee0376037f8139e8ab704dda55a02b14681c341286c6037406830140c99b843762376d1b1e06cc037f01c10cfec379d337086c91bb506f20cff8a06871d238ed1b1e06c906f3038181bfc19fd140d0dfb03810670116362b7e0d8c06f233e519f303caa25e80a0489b649b50de688f207958281225e83cac14c1328a19b742a2014f02eca96a2038e238e90d8c0d8f06db01ba00e0a071003760677832ee63f608028484444781120104e892e4254812a832020ab715ef04014242217050c9289cf427425d8d137685ae05af032bd125c8c2605b7812a415ee98e1055b82e9d130c209e080292ad442785618324a5d8d319005ae195f11e4248f18b5139f19760ccfa1540326804014324a5d952d44071c471d238ed0d8c0d8f036481c981cac0dfe0bba04ab50ac28caf442786321111e209e080285304c9a05d950e388e3a471da1c790d8c0d8f0364836581b6c06e806ef81c981b5e06de0376037981c360e5606ff01be80a8a99814caba65910aa408360ac904844cbe024b932d6847132d505304297026ec09cc897a1e3f19740b83194a0c9a197084e7a13a1137684c2207905b90bb2a38ed0d92070c0b43044809430649423a2112009d098c80280134b8ca7011d0cabc20d823a4100509089560444781120104e892e4c808115412b42bde090885304324a16e4329c092e42d8a2968197654960c92844802d806320657c12110a6086494c9a06360bb2c12110c9285a605a781fa90aa00ada4381238190e0886c606c781b300dd00710071d0376cc94c403d0e4c8e4f439421b180d920d9606eb81c700e240dd60c808c37836301b240e4c0e3b080797658242219251474073a03ac81dd81eec0f7b4298264310a84078c44bd013991bae86ec43630363c0d8a06e508f209b68261031985df45d951c748d8f03760139912f41e32245a34de0b82864943088307cab6c1705183e0c2631b7042a15ef040144e7a13a131ea89bb426096f884e7a5d1461dc10050b828c36438e238e90d8c0d8f036281ba00ddc071003760273d09d089bb42610130413cc8ba744cd0827824221705095204aa057ba17a8336426ec174e84c209cd071c471d21c790d8c0d8f06cb036d80e4c0e56037d05dd00a8a8caf452f86321089024ba2ace18c146c781ba40dd85b620e4c32be14b424ba0a608649437c038e80a8a8cd6186d0afa0bfa84608200a17050a940a970add157113770afe060f8c378298260e030ae8a7f03ef03ed90c1018a747bb01f400fb0628e314207ea07bf03f6c12f4185e201f0401424221925310a851c051d01ce80eb20f8f04bd013991bae86ec46ed21b181b1e06c9036281c401b3e06e506f38491d135e85014b520213811ce10d23104097a0c3c986f8200a12110870043a024a81d30139e900f48558dd78200a1211119e0469049383b5c201e8501439321b18379410050b8286494c2e218880c48050246f32379d2ed80d8f03648367c0dca0dda04d7a60ec4db41c990d8c616230b086c6039303ee8807c6104200c17050c92985145fd01820305e1f8a3096184c0c1781f891efc610e305e3e6e0a6085c14324a2fec17fc0c364523025e8be845ef8301a3ede1b3c06e406eb826bd136c96ea027422138111e10d20802853042e0a25bc097004b9077b226bd0c105f56090886494c10a28d81474073a03ac83dd81f1e0f7b44bd0182009cc97ed2fa70401429825ff8300286080c06a103808220a4604bd05fe51c748e3b46c781b240dd806d0037305ba8086826da080284844298217052ffe88cf023481248124e0a4604bd05fb4be741f301d7c17f72ff90fcf430417be8bfb025e82f4e3eda15fc30ee215632be2fda86081f6d06804683219d00cf206890358847c05bf44b2438e41005090885304324a291812f417da46c781ba40dd804e84273210e0147409bb430801324186c9241135f05c14372838e8135e85e9186d0a460be786e58bcb05e250d8c375e1c74924909cd05014379237991bce86c606c781b240dd007100393038e81bb40e5705d3a13992ab626ee0a6085c14324a18880c48074c0523025e80a0486f246f32379d0d8c0d8f036481ba00dca0e3a06ed026bd09cc95451377071c187704014242214c1148c17960bc9210e0103c04e843762363c1b3e06e5071d026d918768582086905c144478239c2ef613a2080297894363036780dc80dd704d7a26d92dd45cbe080285c1436281c40104e8ba742aa03198177c871546c781b94135e884e136d0dd746ed21b180d92071006f385a285d3c16b896441b910dca86c606c781ba00dd809bb09cd06f246f321b181b1e06c5037285a904db418200b0230ee0b020550030414868200224192ea6082e08bd04004483a22fd08c0882e021e02459128c04a628e3090744832120911ae0946122d0907424c04428242224b908a85cee0802841c021a245bc413c492471d41001120e8906424125b1c108e5606108e120216fe972916fd04844298217050d8a0db6037701c40125c91f605d3a14b80c20279a109c10d226d41c560b808648461f030fc32142d580b545a4208008418059704808221045e85bfa16a82964326e2a52448e16ac41420b82871c471d21b181b1e0710038a82e9d097c062e177d071c471d238ed0d8c0d8f03648377c1bcc072405032191918ec13f20932245a2e0a2e9e098213a20e208712436301b240e380e4f0807861c829821bd40a24287a0982088f09d109e6422b0827840ba235c11de245a19ce8cee433a033bc1a2c5ba20b82861c461ba403d0be855b2088a060809d1068606af05afc5bfc10050d8a06e803770209d13744d560dd006ee04dd04f28242214c1096204b2125d09bb139f08d7122d0530436a21b550d8c0d96039301be8b6545b14200c1b180dd006ee2a3b052c1435100f0a8b06c60da90b5b16f709064acc84828427099e82982291c11cc14160c92900f28d5115016fd0d774b4b8d7a8324216a416fe8d5e4358219d019de06be06bd03219190e863506270c9b836301c98201e41360e208e27436301b3098f417050c928bfa05fd8c378200a10c0991c1b150d908d97436301b240d98071c07278389c81c42d5c860c13b0228419d019de06b005bfa2df90b580b570483a19210d1206be218d06f20b3123198282c241d08c088bf443f0129848b419210d648d66433a033bc1abc0d7f2cf30674067781af80d600b7f45bf22d5c82f42dfd22002dfa19ce8cee433a033bc0d000d5e068b111282b2a35790ce8351e0b82864945db032e8633c2dfd16fc85ac05ab90c682e0a1b900de409af4280a1324131e0ba7427e238991b2c1bc6080285304324a209d0d8a8d8e4364258c90d8c0d8f0364818180c080d9e038e037780dd40caf421a230e913740a5e023084f28200a1705106e083604d7a1324131e0ba7427e10558200a2138084a09af4ac104f18362a1b181b3c06e4038e030e9080285c146c721b211b2e8d8f036481b301bbc06ea07138573c174e84c904d7a25e8106e09ba021a21184278c2cf83f0c54545d3c5578200c2bec7db426bd09c813c215f63f1a15f63c7a2a5e1c7219bc0a6f03e401ff81fec53422bc24c060b8287264727a1b180d92071c0389040f061d41b2126f8403e14cc05340537847e526d206be4360a19d019ec0686068b95e98340a415c2b4c16a416fe8d5e4358219d019de0ce703448343c0800890744832120911b4046e2b2b0bb6174f052e13cd04004483a35790d628674033c8339c0d120d060230222fd10f6087e022702268122c8ee703dc08178200a14c10c92884e02128546109e28a5e0aa109ba868324e600cf24dbe089c05b6256705a80943040142e0a2bfc0ac2884f08b9220d8156c0b0705d3a2ed859341ac90ce81ada0a60851608ec11e4885686a482002241d0c908c9b49b481af90d828817433a033d80d000d170a9888bf8483a170108e085ac024c015a9153e85d905d70c8782002241d11b6046c040ba11d848b43ab80f7012bf469da1a791a7c86740677819e419ce0d0f06830241923ae120a167c3a6a135e84f044bd09ba822f21260238414b00a5c55f2167c1e5a125c84fc04730a06836301c400e4c446208e0241a106c209e15b4856e45af0449861302bf861bc37791b1e393a195e8ba749920e4f8a42856e836306c58613151882982184814bc0c3642a2a1c791b2c1bea15fc2b7e0a4c32be109c042513bf0c0e26fb06494302830d90c244aea0d8c0710246f0c2626ab09ba09e10446107f0dfb436301c400e4c100f246f12c11c75040042302108445f43ffc1fcc879145f78fba861b22778273430d9181e32be0a608649438821c450e2486c606c781b241bae0dde072784c10195e861226a104c9174f097b104f0897122d06c5104f06c60ddd06c60dc90fff035b035dc17b619060ce81a26167c3c3e167c1fda167c1f6609f8281a080085c04547015201f2e879a443f856884dd09df843f92c586bf91f989678dce829304e68200a1094109c279a0d8c1c42156e43021bf690ab201f04004298219211ffe078c0793a3c6c1e4c079503b701e250e620f17078d01e401db6079203ca01e440ea204f80a3403c790c100b3b0a722216c102e8ce74677219d019de0cfb0340035781afe11f905bfa2df929d0122220550907424281298088422fa080089074a610534016fe8d5e435821ac5299c86740677819e419ce0d0f06830205d08c088bf441702518240429b8226a47e60800890746af21ac50ce80679067381a241a0c0817448b210f02304241d0c9085a80a58a2d68093404604340234190ce80679035f01ac423f20c9b459d82d9c5bf41001120e85304a41219d019f6068003430357808c088bf443b81109105c1490048321201143e0a6e02888251816fc8796467302d9c249811d0057f03c7d0f1c8c3b459f8424496d414c10b3c0b3e03c723c7d0f2c858102a8017d819cc0adf461da38191b1e38ea08008907467381a240d7c0817448b247e4167604004483a51b808c088bf4887020b8128c0b7e424024adc358434190cf206b102da0b7e8657a184430e41e39120e94450a2802cec28b2867403400357808c088bf45bd221ec10fc04a620550400467381af8102e91f9043d82dfd255211822156391a0800885b040ba339d19dc86740677835781afe11f9059d8b7f8298216a416ae05ac078fa50bc0f1493ff46730403d0f2c87264727a2cf80a2206c6036484fc51bf60712081d82bfc9ee410010c9092c70a0c219d00d000d5e0a09a216c102e902a433aa33b911360676067784c701a3c0d7f064da2db8129e88fe16fd0907432421a240d7c10c628210460445fa21ec97e4241d0c908689034701a441a4c0d2f035f02459136e0c9b444d8253d260c89db44770306c4c744f3c15fe13b0438e238ed0d8c06c90388037f827b813ea09d7a287c167613ec434024e610ce806be23f3040049d08907820022cdc167e0796466f0144422000b7e49cc0357908c08674043d8339c40bc10010858085b095724400102e8b37059f8339d0f2c8674066f035785bf410010c9086494996840ed0f2c8710438922cf80a2206c6036481c701c9e0c26057f81871181e0caf43310326d0d7c8d7f4360a19d019de0cf606770345c102e885b23a50c2625bd04004483a309815fe0c3a491604b68255e8796421603378167c051109cc01181117e887b040ba40a919ce8946033a01a18241434192532067903588b7e84a7a295c64dc13d43c4c23dc4adc12110a6084a804ab054582e0a19250c5c0c5a206504844298224ec094015160c928c8f46472427118b40ccf0389232bd0d92393e09ea04f41e5d0419448324c8433e439190e4a86c606cb01b140e204dba255249160d622dfe1b9c491e0cec347a0c1885dc136d0d8f0dcb0ce74677219d019de0d3b06bf932e84cb031d850d41c400dcc491e080287114713a363c0d980dde06cb84d54413c18202734488c71dc100509e4842909e10817433a0ce7852f04f28647a323918b4063a195f0661195f065c46afa19d86c341c991c9e86c60364839180e244bbe0b828c8f4647242990c5c072645d3a1b1817ac06e421b909b6486e2265886d41848183c267e0e2086c60723132285838b2688fc853987ff84ca41e4e85f60f1d0fff05f7017e07df41328132c47ee0d921c4a085c209e18be323e0cec343a09f004f90f1306e406cb91e982002299823f286be46bf235fd0d808674033b033bc0cf20680034c033b80d2808bf445f221fc10f609b7040ba21184ebc34981a5e4b6e0a608c0f029309cf85bf216d897f41b2471dc2dfd22322dfa08008907444d81130102e8ce74677219d019de0680068b0118110fc245a0b828c8e496e8c8f884e0c3a82dc82a980c5c0c8f47232391d0d8c0d8f0707838581c360b0702d90590857f8c3a8317031d85d3c26dc4ebc1c711c7686c6036481c980e48429a0b381d0618768c3a430290568457857986cb072586c78de68483a19210a40052121f306c60e5906320cc3052a052b10fd8922a13810d0286760d2d0d8f072b06618483a1921145e05180a730afb0fd10caf4318016b8330c33bc687c1128250c1480087c271a0b80864845fb02fdc2b8c2bfc254e17060b0248220c908cb7065b09c78683219e4358c1591158e8aa6055b0ba786fda37fd0d8c0d96039301c948534412c392c10050862085e104f06804341219d019de068906879150861d22bdd24901c72120e864845b38440025108674034481af88a3c241d0c90868606ad835dc0904890645978126421cc190a120e864842d502d5824e00916492621a25198e06740343035dc120c8b0f0c85090743242129016dc0482464da42b434341001120e8d5e435821ac50ce80cef033c8339c0d120d0f068301209120c84a4048b2235c093046b20e4c0e3b20710aff243d0fff06b7035e892743ffc0d6c0d7705ed864085dd8ba78483a48e432441b951b1e1bb20d8c1c1621b891f6136d087f027a846082ec0c06843f0460890f8e3b8291065c8200a15890adc8856041d882782a9082782d502d5887cc37ed1bfc86c6036481c981c7648560ac890ea05538827822a8827833a068686fda37f90d8c06c90393038ec826c120908f2205e0ac486c91bfd0b5a20bd043e043d102a836486e68872a1b180e0a07260826a38ed0d9206e606ff1213861da415061d4170521b889b64903a47fc0bd2056242ef0ba78298212c80888231e0aa01592080290dc44db247fc0ac48af7441f010a4413c10050b828ab6055b82e9d0980209e0c908cdb03370c9b8200a1705097c097b05d3a265c413c1a011a0c8674033c81af80d62114b16ff0401486e226d90994097e104f040142190217c413c12110a60864942dc828d8146e091b0248025982a2c2cfc8884100108c088bf44170211c40bc1a000d0c44ba17b411aa08e50472d19bc469a230a47160bec0bef08c281e5919bc11bd4344a345d0ce80cf606af035dc0d82465a0800890748d204540120c848245bfa12901abc86b1448b219d00cf208d7024c0339c1a0c08174423845e8288846990bec0bef0f2d078e45f707e183432343d0d1086740677833d80d7c06820358035ec232c85350537044385bfc1921231e078e47dd83efc17dc11890fc3064842fb02fbc0f2c879203ca03378190e8c8648760b7f876da2fbc3bc43ffc0a8c073c075b83bbc0f740f9e03e901f511f5c117422e70401481da10c410bc400a20203c6a22da1f2a080288274433a1b150d8c367a08028f1a42190217c104e8d9743660389c08028530478d213e4086408274362a1b210d8c06c9038e0393c89e4429c687c10050a6088274362a1b181b3c071c087688678483a241909048499025209168483a19210b6c05b5048b22d6864dc1b150d908d97436301b240d98071c07278389c201e44620c908cdb0337029b814de0c9b435f21b050ce80cf6034001a181a2e0906489184828362a1b211b2e86c6036481b300e380e4f0713904d8483a22fd08c08946024c091685f302f7c5d3c4000413c226c087c245a0b6a43f615fe41360ce80cef034481a080d600b7f48870b7e86cba4088885c241d117e910508c106c5436421b180d920e46072790a682530126848b419d01aae16660c702cda0b680b6721fb04f91e3509074324216b016ae0916464da345d19ec1b06110c24ba080285c1486e22158132e10a8158d097e136d04f9209b065a06638c9b82e0a2b1d0ac8855c2151065a16b705c1437201c7018768c3a486e226d90bb805e9174f0530427c84da84bf8ba7835c016250cb2301a158e8564461d230ed0bd00bb7174f06c60e39071c471da1b180d920710039301c9084942d580b54091645b70c9b8483a12b812bc245a0b6a326e08028581030d21c711c7686c6036481b141bfc082742a9056482d4821fc16fe90ae0ad105a905bfa2b3d20ae357e0ce81afa0cec1aaa0d8c1c9a195e862c174f0aa6174f0cef0d0505c14324a323d191c8c5a0317041a8657c192518b40cbe0b2905c14647a32390c5c41ca0a72852a122d092e4413a1b710d921b2220f219260c928710438921b180d92071c07230393c186c8c8f46472316883bc19250e388e3b436301b240e2007260392107183028ba7837401bb8137413c6191c907606678caf82e0a323d191c862c05e78ba78647a41b8197432be0b828c8f464722ed80c722e9e1b6c86dc436301b240e38071208250c3b83242355c0d7c059845b38c9b85d3a15442b1415150a4832be0b54326e0ce8357a0cec1a96183e2e9e176c281e0b828649430283038819416d048b430ed208430ea1876904a18750d961bff0c1f02e0a1925174e860403088caf830883038657c17050c928610030902e9d0c0832be0c202e9e0b828be702f80ba782e0a192518768c3a43030303c174e8c1e195f04004483a3ffc0f8807d403f9101682002241d1e340790202d040142e0a25ec097c400e0d98389e080287264727a1b180d9206e40364026d909b4897b02650827840ba245919dc8cef1a2d0b4607ef900f85f787ca8298219250ce00672195f040142e0a26d909b4897b025f0132009920ba74413a389d0d98365e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17812 21907 == neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17812 21907 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 40, 65, 72, 87, 97, 152, 181, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| neg 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b20 b32 b36 b43 b48 b76 b90 b103 b107
