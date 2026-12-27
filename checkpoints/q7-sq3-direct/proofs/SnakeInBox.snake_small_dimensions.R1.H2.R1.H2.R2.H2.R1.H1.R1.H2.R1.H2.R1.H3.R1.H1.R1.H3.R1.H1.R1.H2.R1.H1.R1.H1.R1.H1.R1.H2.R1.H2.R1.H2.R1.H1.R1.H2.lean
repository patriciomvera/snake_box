import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759285257) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007061)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999397) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995733) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415))) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 117111478853765) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 113812943986823)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57729259986953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 57729259970569)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (leaf 48933972287513) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928797))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007394360208863641758) (leaf 141302345441489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507057856721) (leaf 132506789224625)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 136905641238745))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4358455)) (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433)))) (.fork (.fork (leaf 4309353) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4456839) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 116562057658446) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcc18e8a7e053f846f169a2ddeb425f126087cac87fe3063a29f814fe11bc5a68b77ad097c49822ceca540b02315a31ad24586d30502142414f6053e2ef5a1684c1766060ac890ffe3022012f8144e60ae03fc01ca81d6c0f0f03e103e981fb6537b1dbf07fe141c182a5b3b25dbb0ee50fff3022039981cd4073a073b83a1c1c4c537b0e690a5a43ff03ff81ffe5e0b302218118c090605f0733039a80e740e76073b839f81cfe0740474323a1c1c4c5e141422378550b140b7f02d0839e9c0c284be05ab01cd1a6f68a6a0297014c414340a1705ff816980e708739439f34e4129c2842502320954d26080cb6465da3679196e065e0358019c00cdc06e02877a14840a4004805492212299fdd8118a2a3786ac08c6048302c15911bc2859d92f0dde1583ff03ff8bc166044302318120097c604242a0024bc092c09270495178251fde85a1bfc50ffe2cef8eb787ff178643c443ff8bb4e1fe6a5cc5deb42d0829690ffc0ffe2f0597e24bff8847c047d1804c1ff4072e075f03c5c1f1c0fae03f901fe81fde87726fd9b4ded50889f9142d31383c124c052e029882868142e0fd747afa3db916ce088e29c8214a029c29d56065b2a491196e043003383c99852d23ff8bc1659d9058b81fe00e540eb6078781f081f4c0fdb0fe483b7da6f68a1a050b81eb91ed6a54f28e697878a4d216b214b487fe2f05977ad0b425fd02ff103fe80e5c0ebe078b83e381f1e0fae03f903f980ff4077269bda12019c1e0a1a050b836191ebea5551edd0a5a47ff1782cb3b207f8039503ad81e1e07c207c303e981fb607ee076fb4ded09008a1709820f6b852d231dd1ffc5e0b023c811e809025fb36cec81fe00e540eb6078781f081f4c0fdb0fe483b7da6f68a1a050b81eb91ed6852112a78954d1b3c86b003701efe852d21ff81ffc5e0b07fd01cb81d7c0f1707c703eb80fe407fa07f7a1dc9a6f6a8444fc8a16989c1e0a6a0297014c414340a1707eba3d7d1edcd39052a9a5385084a084f06cda36790cb8901f46ad81ac019740d8603700339e8fa41ff81ffc5f8407f7a2d5af0ac3ff8bc1659d902c483e180fdc1fc92973167550b505f5746ad21ab91abe86b246ad835780d600d6606b5835bc1aee0d7e06cd836f80e0406be06dd81c040d880df704cb21329bc745f602f480480856d023b8beb05f59023621151129c6812091c7cd23b0e10060802de0b2f5ba23b8be0404126f8817cf11ade86b8435ca1ae91ab60d5e035801ac41c3606dc0360036780dc209966f228106412ac046c42475f22863bb782cbe2a5f296f22a12a425f88d9b43672634c1ab60d5e036b0386c0db204f104fba19210c5875860802df21023621b050d620d9f0ec38996af8a05418200b782c091c18d3043ba20bc132c9d350367215051abc06dc148d58ea08030a46463bb782c3b8019220802de0b10f584c10bc5e045e0294011b10832099646cda356c0dac04f095f304016f058102811765ef4023637bb126085e2f0294012e008a8d73346ad8d77af05835fd0d80a1df06af01ac00d6c06b93a6f5ee4435c21ae51abc06b0035e03678bc8a115218ee88776f6b013291b3686ce46ad835781c3606b6035e074dd08a892583aad5e0b2f62826591b3686ce46ad835780dac1d67435b01af00db204f10e9ba11510a40062c09f50ada2f0597ae91ab61d674255012a008a8886a46bd21ac06b7435ac1aee1f3308a904016f0597a8009008d8646c3a4c101ab60d5e06bb835f81b3606be04cb21329bc8a5ea442050108497241005bc1604124230de46af0597991bd128d7e436021b0543d60d5b035801ac41af60dba035c81b801b3e04ca6f468118423b221de12dc08774487179382a0c1005bc165e7046b7a1ae50d7491ed06ad81ac00d620d7b06dd036780dc204ca6f3a2108412dc046c42429793889c41005bc160412423092b9af333792409948d9b46cf2356c0d600dba070d81b82f2ac1005bc167bba0802de0b04cb274d41b368d9e46cfa356c0d6006b106dd0386c0d7206c11007231dd3d5288be043ba24380a82980f063bb782c0a588ca706551ee88200a7aa0084211b2083211b215b45e0b04cb213290954094e02548759d1ab60d6b06b79a0482e2b782c4aa604b9025b017590bc204a8061d218610a52787ebc16254f08f68954d202206ce46cf235780d6006b60370176a4bc16048042940793c3aac74debc160dde50f486f0a6b782d5a6ec41ff81ffe078c6cec8e6b832cddeb87ff9782c0a800a7b053f024bcad18874202e05e0987ff176e87d3c1ff81ffe5dfa6ed3824bc991e84940495839ac1cec0e7f07433454509008bffbbd907fe07ff03ffc1fde87f903c403e180fdc07406b222249c125404804fe495afc9c441ff81ffc5ddd07f703fbd0ff20eb703c403e181f4e07ee1a68959110a2967560ffc59d72cef9769cbb745db64284829e8ad18d692141c1773db3b20fe6bb970fff2d0d81cd150d545460ffc59d90fc8a3fe80e5c0ebe078b81e301f1c0f8f07d701fe8bb7607724513971c03ccc14526b7c1ff81ffe0faf6cec873c83ff03ffcbb5e0e6b073b039fc0e8576820ffc59d903c603e3c1fcc0ff6bb51052199ed5d5cbb4707fe07ff83fedb3b21d120ffc0fff2ecf9675474341ff8b3b20ffa039703af81e2e0f8e07d701fc80ff4077266b7a12f813b4568c4fc8b7614bb0624612ec4012011b0ca45f0d890c7752190496122c423b8bb048b479c1f0401452d21ff8bad28d5b06b78366c1b7c0dea038501329132c863a431ca8b090df28df746af035981b7606b22cfc01049095259391ebf06f82c9c229690b8a87fe050d0285c1ebe8f6e68e6818e90c72862c6cc10a5a43ff01188b436d9d907fd03fec0e5c0ebe078b81e301f1c0fae07d781fc80ff45cfb447701204b40a8585142222c580b101f916e96174d45078dd1e6e442d1710982050c069d23d7d196e5b900345134907ebc2768457e08de4237212102ebe8d5b06ad0379ed08417c4ba3c89da26b821be10df28d5b06af035f81b7c0dea037a02379ae8644de11be8a5a43ff0a0f1b9108a16028603db91ebe9f1c429096e400d808fd74358015240dc0055202d102b19adc8068a468b211d9196e0cba02dc81a441a9e0668069701a84953207a6427533d1852d21ff8b9d0568448de22768b9108a16028603db91ebedcec024021178b3b611ba1b0cdc7606ad96e423b3c1ff80b0a2844458b016203f22dca846ad835f81b3608de42373733cb9300480436221ac01abe5cd308de167bc3ccc100514b487fe025f5cc38200a29690ffc05f12e5e012010d8886b006af81be89ae0283c6e38228580a180f6e47afa22f808a0104a08028a5a43ff0122808bc08bb12c623db90b440fd74229011441ebe8412428501ac9b9100d6603cca37de6b8429690ffc0d86037c0120109145c9842f8935c04b18a83c6e38214301ebedb9002d10fd7852d21ff80aa45c8b425f171c10a180f5f6dc803f5d0a9205a21a24a8c983ff046f0456e1e660ffc04be2e3801f8198f29f91053f829e8b40a5c762e3c2356c0df044c92245841d45c3435f81bd5681a1b0c86c446ad81ac00df444c98a1f07fe02ae16ff50be2345c432c834e91a7e8a2a065b8198419dc0682034501980366c5c0a2e27b71601faecd24142203f39996967fa0b8a889f046f235f9450e8d5b05cd0386c3260c23a18ee87fe2e1715a315088cd2407ebb70e009008d8643632356c1acc0d7e06f501c280e2008de431ca18e9611c8598065305c1863ba89e04814063a51d9a315c1ab60d86070d926bac9bc1ff80a7409d7027501e850f4cdc1746ad836180900dc1b669203f5db7205aab47afa1178093c56a21edd07fe142203f3916f497120ffc0d7e0385023790c74844403128e0b41ebeb93f07ebb1d9d9a48a1120ffc0d5a46afa356c0d600dea070f170019a4859be1faf07fe14220ed387e741ff8b6f60f5f4289019640ffc5b9007eba15240800840143ff16ee8795c846e4f8e0111008a008aa02d10a32409008d8643622356c0d600d6b06b7836f81abe0412441b822f81edcdbc044eb81480ad188541443ba161450888a470217015482508868a468b232dc19740cb6067f8341c198c1b360204a2778082c85004251018c4d9a41ff815b407a14435106c0b72210f21afc86c046ad81ac01b0c06e003ff0168851920480424081484b732568c42a0a161450888552094235b900d148d16484da32dc197405b903488353c0cd00d2e035092a643ed21e9a0ffc09ce04eb813a80f4287a660d81687d2508a1120b8a8452062d023791afc8d7f4360a1b091ab60d5e0358835981bb606ee06fd83868727ec5a145eb818090bbc52d209e40659051516a8db5ea5b67444f823791afc8d7f43602356c1abc06b006ed837180ddc06b9058d87a6ed54c31ddb654db5c0237235f91ab60d8f070d8ed440c908a5749330a5a42e2a1ff81154045e048f022ec091c0f6e52712356c1ade0d7e06db836f81bd40dfa038508ecd10ee88de42a0a170524560a46426b01660b26e863843572317817ae0d5e0301236681b560bae09e1027180f4c895e02920dbdd0a048cb70342233b8197419a6432e1b368200a29690ffc0ada0240236191b0e86c443632356c1abc06b006b3035ac1ade0d7e06df01c281b560d5f0388011b911bc88aa02220114408248837045f010841edc88774217021a9611cdaf902a0a1358138c07a64274025780a48196b4d9b2197127508cba0318b6f8863ba32ac194e24070c7107fe04e7014e814ee09d7027501e850f4c849e20d816af0b5c6048046c32356c1afc046e44555adc844f82dac11bcd79005c3a35fd10ed164e08028a5a43ff02b6809008d8643622356c0d600d6b06b7835f81abe08de42288104910d408be021e23db90b0a284444af014900aa409864677232dc196c36f74d9b015282b2429690ffc048a047716aad1154045e07b7225780a4809864677232dc196c36f74d9b03059d25411b926b035fa15b4089f05b5816690b328c57153f07fe07eba1524b492568c42c28a111b4f00f6e42d104a110d148d1a60d8032dc0cc22924465b034e80cf41b36112181e99149e0401546496934b4fe046e446f222f8082488660227012012ec0361a1afc86c046ad81ac01b0c06e0267a848084fd0237d14b485a202a90a3242508d6e40345234591a348cb7065d01984196c06980683019e8366c5a5a42408f1d908ec84a0044b95a95098c84c44299013f84f34100509008d8646c3a356c1abc0d7706bf01af811bc846e422a21028230c3569b3d48d5b029128c6852d21ff8139c09d7027501e850f4c849e051b906c0b44204006d0f968b40b445a2209420a9a054fa0409465b232f911bc8cb7065f811100d0406812af3040044af0261919dc8cef465b832e8196c0cc624c9810250b444b320b0a58aa508907fe265a03f390b0d62aa0ffc0fff0735839d80e780e7f03a103a190e88065a051559d58242967bd1b3c8d9f435801ac40dc006f6036095d0c2a0d31ec5c3567f90d8086b0035c81bd8170e890f087908de4908212101bdc86b1035d043c863ba12e012dc087744870243c0a8285c14655852c8200a1329132c8421020c841286ad2357d1ab606b006bf037a80d88046e42402247850d017060ffc0fff075fb6764733c35f9443a1b0209dc058cad1934c4184b568cac8f364d8b2acd9cf5a620c25a9c343ffcb32c853a02770276ca3640734463bb66f8b33859b4432422dac113e579002e0a329abea431dd1ab48d5f46ad81ac00e140e1e031d2192118ae6afe18eed99c0324366bcb350120218ee8d8643622356c0d6059a04653192482e2a2decb3408d5b06c31171517342287b26f0d7e06f501c28ae2a17061c36871046ad835981afc06c6b26f0a5a47ff95a310b1828380587816281ccc0e6a039d039dc1d0e0e26073d365b8b2e658526b5c32ea80a50091f039ca627d1ab60dea038501705727e063a439c216600a1457d2039a22d1e8de565bd1ffe596328628738a8a8d91f87ff823b816d6595e6cad961490a4207386cb194544af57376214b48fff025f16360b2721cd218ee86485461c59f863ba329c19561924487385c187ff03ffc0ff0072a072b03ad81e1e07c207d303f6c0e80b4d11d00a2c5cac88cc0503ef212f8a18a22bf123081eb914b48c7747ff01921ad7e5937076fa2868168f4dee346a100617fe114e45fb01be10df48d5b0358037a81c3c592b1a68d644863bb648cad088b87429d0d31016d619920c91586d28a8830dc161e57d09bb10fff2c1c161e108c458d02b4621614a17a586d2c82a2ffc17fc5644541e2163050888b0f2646239981cd4073a073b83a1c1c4c57fa0e7d0c7747ff03ffcb1d207f8039503ad81e1e07c207d303f6c0e80d6446971344e9162e04be123096149980a22bf046f212140c90864c0e9713090f45420b843bc3ffc0b18284442c502c3c1ccc0e6a039d039dc1d0e0e26039f239e9b0a485a22c6c15d6541e431dd48c250c6115f8192111bcd6bf0242848087ff827382378b4c41a68a13b813ac04ec0733039a80e740e77073f01d041d0e0e26039f239bd1cdcd8862c58a2c3c9968289f6c49031dd0c908e1b46ad837a824211d9e1ffe0e7b6c4aa16140b140e7a42a4829690aa405a21a2484a110d148d16468d306c1196e0cba0330814b80a620cb6067b019f81a740cfb033d06cda57dca27db12448729b0d0c7745bd83298324886394358038690d8806f606b3012010d8448421ffe05f1061b8453917fc06f8437d239e91ab606b006bf037a80d8805a27bd70fff2c39a13b813b651b20e69568c6c36961ad17fe564468a8cdd887ff0c25872b429691ffe5851541c016300b140b0f0733039a80e740e770743838981cf4873e439a346c90b4804be299ca28680e70d852429088c3ab59d5bd6b96429691ffc07f8039503ad81e1e07c207d303f6cac88d2e243f523b7d097c05a4299ca2868142e07ae47b5b47340c72863a46330319e31e4296918ee8ffe07ff814e00a74568c6c0701fe00e540e56075b03c3c0f840fa607ed81d01ac88d2e24fe481fa9097c4c05123088afcb0320edf42d214ce5142e1efd1ed70401446f211b9091c56b842420113808248421043ba7eac26543ffc5070309602c601628161e0e66073501ce81cee0e870713039e90e7cd7e86bf5b5ff097552e9e11dc0486aff305a2aeb30c776bfa2356c1bd457ac0b830c7746f38386cafd805c1437b21ac03e1e6492238031de14b48c7747ffd7e4852d231dd1ffe57db039a346c90b4804be05ff94ce5142e07394294a462863bb5f4d194e578846ad81be0229c4a060c734c1d11bd57bb65d51388863bb5eadaf5c57c1444f92ea8313e8d5b06f501c280b8285980324218e9aeb6387aaf6e8d5b06c315eed16d657900b83048065d501238983a236e18ee8d7e06f50236d0b82848e05b59167c9754192218ee891f0655a8c3abc6a23b816d6089f2bc80170551868c774653019503248999b4358014881bfe0e072bc50376c0df00b1b08a7018e518748e165444035780ddc166a0dec86b0036008deabc395e24aec08d5baf11227506bf08de863ba1144aef0907546ad81c28aef8114e031ca329844f0a30e0df490d4435802dec9b1d5dd00b828dea46add7608200a1660aec08d5b0385018e9229c86f9437d237dd1abc06b006b301b200d880e1e035901201082488bb3ffd0d86037c117150900914e474306b0037d114e85ab028a8ae7e85f108a721be10df286fa46ad835780d600d7e06df037a80de806c42ba335c0c519212020a82cc0e4477031dd11bc848608e005c1a60295ca427104c1d2b9a21204adb88a5a47ff814303e381ce2ae6212020dac0db650d30c7743242386d1ab6227847670c7742a0a418c6df55afc18eed7022b7ab5c310c640ca62b8f21220ae0691ee0b8304806b8a21ac01bcc06f602e0a42a5450e238f1eef88de82e2a2b680df40e1702eb218e9177e0c57472d06394385238691ab60d66036115c0c090090754815048511bd0c7765d5232ac194e1924431ca1ac01c3486f606b3017050d84048611bd054146df236fd0dc086e146ad835780d6006b1037c0386c1bfc0e17038215a7c0c74a88831f90cda4337232dc0cbc068a065d81a7868b8a39e08028fff2b60a3178983a08de42372227c089c08aa039f210490a9208be039ca1548ad86106d466d219b9196e065e0345032ec366cfafa14b485b923550c774c64992482e2a36190d888d5b035806b280df465b609008d8649c42356c9754a31a0a4205200240236190d88938846ad81ac0359406fe038101c280df4209f31f9055202dc822dc2d04296909d0095e098505c5463ba1505333686e04370a1ac00d620e170382019210c64125b31f907fe07ff03ffc1fec8fee42c6074283ff03ff81ffe568447fb23fb90e84865a6f5b0ffe07ff959950a800a7b24a3159c40ff20eb703c403e181f4e07ee03a03591174029f714493824aa97b41ff81ffe092f024a024ac1cce0e6b073b01cf01cfe0e8643a228bfaa5d958acac88d62e2b1a358e00cb4564e2b2ca3bec1eee4df20f230fff2b2a159451d4e564b0e790fff03a49592c735d37c89bb68e96ac970f0e03e9137c83cb55915ac8c0b5626828458669342d5aa16d58eab21d44eeb19d58b8ac68d63826ec2196893040f262a0891eeab1843ba993041d920802840e040f137c871b41ffab18c3ff80f1151260f1950ee0f004df21e4f05c542ea02eaa6f9c10050b8a87fe07ff03ffc097c558a42a102eac0e420e4603a903a9c0efc07ba07bb81f440fa40fa747d7a1f681f6c040c02e701cf10cb4558d2b0422ffc16ac53ee26821407809009095187d0a5a476bb4ce50a680a6a0297014c414340a1707aba3d9917fe1023026522659095c04b6049d825381e8e8f3a6ae1216a40b4c07cc47cf240910d6206c5037081c30436e86092af1a38191abc0dfe413f08df430f356e10c1c14e1421281190196c865c465da32dc1974065e0338033e819ce0cfe0337026ad09c4b3fb421702468091444cd024023e6d0a424ca402a0a46610a0804f818df36ce46ad8386c087c86ba46bb21ac41acc0dee0382c70a861f21879ab4a53ee2ad581201ab580f9e69c803e6da014932dab1d4d34212d0d8643632356c1acc0dea0388470a82d303e79a7200f9b461501858ab1c8d5b06df01bf8ab2a55984290209f863ba15050a505f5e18ee8ada0290819211836894e0433b412870dd3e382848289ca6f63b5e080287fe07ff03ffcaab6840e0215023f811fe0e27471501c601c7c07220394039591cb40e5e4399011e011ee3695432d035bd0d7086ba46bb2356c1abc06b106b30379c0df00e1b06ff037b80e0a11581a138e6ac8e14bc10039234e190a120a272846871683ff03ffca98454c86a6d039981cce0e6a073581ce81cec0e77073f039fc0e820e86474381d101c4c37ab073d35378a9e0d50f05ff810056e5c55272a99a1c091c0e8d5b035801b001b3c04ca44cb2759d08320b5611bd0c3e430f33d351ab60d6f06cd837a86da686fa43580387825951c2aaa288d5b037c0386c256684014703a1c150d600d660360036781aec04ca44cb22558082484210965046e82e2a366c0e04099642f08c3e82e2a31dd1ab486ae46afa1ac91ab60d5e0358035981b7c0dea037f01c080e020e1e06fb845606d5a3b76061f2187929bc209f45cd018610ca80caa02e12150509104bca14b48fff039a34ce514340a1705ff81ce10e72b72e12a9a953c1b368d9e46ad81ac00df00e0725670fff02848289ca11a1cd20b8a8c7743ff1532517540c47031203238191e0ec605cd82e7c0c880ffb456d0145017ff3b8ea8b93a2a1ffc07f903c403e180fdc1fc974030ffe07ff840451c368d5b06b78196495a410050ffc0fff02d095135a8b6d4ae420881c640f18878e0735a196aa2e41ff8a9520ffb07d781966745410050b8a8fff032d1525d0a8a0546072303a9c1eee07d207db01cf1a93452f70f99549805a38ed78513d41987ff9521511fc08ff0713a1cc86d2a8d6f435d235d91ab606b106b301be01c360dee03828456238543ffca8ea0e67073b039fc0e8837ab073d22d1c0e688a2705ff889d050d694981ef48b8782e2a31dda8b88c47031203238191e073003b083b181e3407c903ec81fd01fee0b9b05cf81910a8c00ee76a2fc3c68513cc6e8231142350a1337c2a823505a1ffc0fff03fc839581d6e078807c303e9c0fdc0740497283b7da5cc0b47a5c50ffe2a1495120a2764c681e5d0fff2a1da1968a87e8e46075383ddc0fa454380e790fff26f901cd91c6d50b20ffc0ffb07d7cd7aaa1623ed81e4cc982076bb34149a4c8dea46ad8361809008a2aa7dd4df2079b15046a0c41ff81ffc0fff038c81d241df60f0e03c421e310f1c0e6b47752196893040764451514fba9f5537c89c043c9e6f5652ee297883aa80f014ba2a8188e9f077d0de6c9be41e42a80a8ea6077f03dd80fa030c026f90792a9ff221fc1d1e0e9e03ac0c3009be41d2a080285c569f121260126e049c071781d241df60786078701e28a7d20eea64c114fb43b2423ba700428a816ac4d27268210b1a9f3a289cfd1c1d91a11a85090811cd8789690c77a9ee21c500e3c0e4f1860137c838d54f489be40f2f03ba03cac0f2c0791074b13274a7233762080085c4425f14eb50932049a049b01d200ef80785104e8d9d81dd6843e452d235bd1aec924246ad835980a220a1e070d81c140ef0877a461f21879146e06090307053781ddc89cf029202699226813829f6e53a543a801f04262a076a685ca1424921d4e8d0eb2c302618084014221022181d76539203a32289c20e0046c46bf21b051ab606b1037c0367c22b0dc9608c439e8a14d0400446fa15247d7c868a468b21a31196e0cba065fce6f8200a1ff81ffe040e047f023fc1c4e8e5b072f325184402da560b8a87fe07ff03ffca6da8ba6072d83fd91fdc8742432d016306f5651411f7f040143ff03ff81ffe535f299ca10401d6e8ebf4733a19680b1837ab29230eaa8200a1ff81ffc0fff02070207810b608fe047f8389d1cac8e5e423c023dc928c3096032d021ed1ade86b8435d235d91ab60d5e0358835981bce06f8070d837f81bdc070508ac11c29728212d41e08144cc392431dd0ffc0ffe07ff94c790ab8524603fb03fbd0f100f8607d381fb80e809fc92990216140b120fca696d81450a5cc529f07b5a953e8f0542990a80e8060ffc0ffe07ff94c441fde878807d381d010fbcd2e2458b814f80a80490e0cb207fe07ff94c301f5f4bd21ffe5301297714bc4a60a9f9102c50e7a87ff8deac0f0052e81cf5040142e2a3ffc0a8a0546039e21f310b18092f0300378a8300488382402662437d43a19125e1f919d150fff073fb4ba47ddc1ff81ffe0f8f473b23de93f22deae125e1f91618107fe07ff019600cb23fbe0ffc0ffe07ff83fbd0e8087de458bb9508200217110aa40459296593b19696a3bcb20e5a1528152c05492925017310812863144fd08df42e2231d929c2884f0212832d90cb88cbb465f21981196e0cba032f032fc0cc20ccf033501a281a3e0ce7033b01a100d32066e035481a041a560d3f186914790119ea27e458d018c40c6030ae02e62321d1136854a02da01828090415e211be85c447ff03dada39a524942c7015484a9e52684a70a213c196c865c465da32f9196e0cba032f032fc0ce00674034101a280d4c0699033701a041a5630d204ef82c68a4ea04766939a15282508d26902ed017600f5c844613d505b90457059e852d23ff8a4d207ae42230147013cc84f442522f274314d493063bc100111be85c4463ba3ff89d8cb4b51de581528152c41cb42e63492817960409465b232ed44fc8cb7032f022b80cd4066e1869011d908d4844603d72316895ea31be08b13e160b588dde523886f0846fa29690b8887fe07ff946f01ff60ebf03c603e3c1f5e0fe603fd03a199ade892f04ed012f8a17285851422214500cb24e0f28ef25385109e0425065b2197119768cbe465b832e80cbc0cbf0335019c00ce80682034501a580d4c0ce7033b01a100d32066e0340834ac61a451ed42d303f5d0aa4054928f202b191edc89df287703d7d4aa68d9b46cf2356c0d600d860370147d008ec8481044702d9c09008b2b4294017600c549d56051f0f2743d0c1ff8091405b90240313340a4233d10f4d246128f1a1ff80aa451e407eba2c68a18a30ad1ebf0549a2290c7743ff03db9a39a4af50c7351da43ff01698a0bc3f5e0b8a8c7743ff1472c1edcd1cd031ca18e918ce0c662763215248b303f5e0e14a4710e19040042e2215487796045927633072d6774054a054b0152468d01d034204a2f2d13f43ffc0cb451330733839ac1cec073c073f81d040e8946c21ffe49820e6d515042c28a111161e5151425f0a1a813b60bff28ad94651a262849404958170009008d86436224e211ab606b006cd81c080e141aca037d026593d7a63f2a31a869e469fa19780cc2066e03303bc4a8ba232ed0cbc066e1869011a90888348507ff93b195158417b02a40dc0c0e7c873842d303168727e870a470b2356c1abc0ddb037714b4a8b787ec50d148cb7066d3bc482002171177888cda466da19b9196e0cba032f01a280d320d2a28ae01025154e0ac742a501524a2861732152d3b1a0cd4866c465b832fc196c0694034c034e80d1814e1a29b4982507950b9453d829f9e82c10010b8885860fd8b3b190a940a9602a48173108128b1a022c33b283ff03ff81ffe0ff647f7344cc3a143ffa84e43ff81ffe0f8603f701d01740285891f95092f02c650b987ff85385109e0425065b2197119768cbe465b832e80cbc0cbf0335019c00ce8068203450339c0cec0684034c819b80d020d2b18691438d0a925106039ca237d14b485c4494221164119e844904470277808ecbc9b42dc8149417973a3e18ee8fff04fd0953c13be50ee039c2954d1b368d9e46cfa356c0d6006b1037001c30a1de85380290917150c90862c06330c6fa6480541846fa29697a8a04490467a22b808ec920b428e018a00948279a11be8fff039f22c680b4c2461286281ce1a18c50c849820898c0900848105b5811d90b828b6f28678a396864c31dd1ffe05380291019213c6a44cd1cdf0fff185707398477230e9c9fa1c290e188d5b03588367c132cce1a09950ffe07ff81fd90b181d060ffc0ffe07ff94299180c0e5a075d81e280f8a0fab03f801fe91fee07f643a0a13b80cb430c024c10f2fa84c229fc20228e1b46ad835bc1ffc0fff284da196895a5260879741ff81ffe043e1d0d07fe07ff03ffca11a0ffb07d783fd81fde8e8666b7a276a74543ff81ffe505d24c101e580f220e96071b01cd90f300f2608de03cb91e6c0eea03cd02d1c44048510051303c7d1e3cd06a4a70a116467f0a7e34224812281e5485a60834845387a3e1096216304005d7b09fed0b0c05521de593b1908b2354102b322a58677538060a933b1a097c09db02e2a31dd1ffe4fb728282311c0c480744428a02ffc22aa31be1ffe5046471f81d401df60f7703e3039d90a28130c282105c547ff94101174c0ba7072dcf8a8200a171518ee8ffe07ff940010a8c0a8e072303a9c1f4e85ce039e2145017fe0b4727d5b4018a04e8dea46f72356c0d620e1b038212d3863bb40850e048d5b06eb8386c82b430f90c3c8c2aa0290ada0240236191ab60d6b06b78366c10fc8996426d086a863ba418c15b40d6f037881bf86bdc0c774bebaa31104fcec45170ec70a4487952f82d3134d0996a0b8745c322dadb61410051ffe4ffb420713e8c713c10051ffc4fe9440f83add11de051405ff889d09fe00b479f574fb94381238191ab60d5e070d81bc9b3ac31dd1ffc4fd743c42145017fe4d8746cda36791ab606b0070d81bd81c0e061e63852168425a53eae11be8a5a47ff82d1c9f568579028a02ffc618037371d00a3a1c5a4c3693439f25385196c865c465da32f9196e0cba032f032fc0cd40684033701a0461a44f1b030f230a932943ff81ffe072903ad03c380fa407ee43f883fac1cfe9f97428a34478200a3ffc9f42840e040f0389d1cb607321b4aa1451100c171518ee8ffe279e93e3d0ba80baa0623818900c8c0ec605cd82e7c0c8807f947ed214500b4d37c20b8a8fff27c3a2e98174e075e03a122ffe746c2ffc0a293e126774d1a21ffc4f79475383e9d1f3c85a6269a02e19170e8b6b26a5cd228200a31dd1ffc4f6a440f83add11ec0eaf530ea169851868654065301879260a64921ffc0fff27b201fe00f1039ec0e81040142e2b3d2c0c3ccf53424e024e80ba230924783a366d0b4c0d5b26a7b34d08d8a4e04170f0fff186001cf90b4c298844774d6d837c0386c8aa43ffc0e048e0746ad81ac01c360d9e18490c2600e7c85a6130eaa62116f6c23a11be8a5a47ff816380a924ef80733839ac0e780742074381d101cf6b737028a02ffc51f84ec64a70adcb8196c865c465da32f9196e0cba032f032fc0cd40684033701a0461a44f0a43812381d1ab606b0037c0367823cc04ca439ca12b808b208cf42248223813bc0476429289fe861f218799e088d5b037c0386c959c171518ee8d9b037f026596da685e1037d21ac01c3c209f426c91518200b3bc5103e041003af03b180a28880a0b8a8c77456d0145017fe4ee242ea02ea8188e0624032302e6c173e064426f68c6f863ba3ff89d9a8788478b0c2491b3686ce46cf2356c1abc06b0070d81bc80d7206f60703818790c908654085605c282e2b3a350fac07da02e703e6d9d8a3bcb7d7d14e14212832d90cb88cbb465f232dc1974065e065f819a819ce06760342019b80d0230d2274d03d99087c8d6f435c21ae51aec8d5b06af01ac01acc070006ff038381b3c0e17038281329132c8c3e430f212d8413ea1d304a7018b8637c296908b208cf42248223813bc10895e4da16e40a4a06312266825a84ff4171518eeb401618107fe07ff83fe80e5c0e5e075f03afc1e2e078c07c703e3c1f5c07f207f301fe81d0ccd7a497281dc99c3085a1028a01ff80b4c05a907ebb39903f0432d819b40ce60338819b050c604764457016e4119cca9160d90401452d217150ffc0ada2707810f91ade86b948f68356c0d600f6e46ad01ba41bae06f807078386c1b3c0e17050b811640ad809964265338d09c7e0fce67208104912ac05d642f7017c02c0c1005108c160a08028a5a43ff138a43ace84124255012a012dc0f5f670f87a182e2a31dd0ffc105507e7338a43ace8b9a05e3031bd194c31aa14b485c543ff0253c12ac04a903d0a17591ebe896f0224828dc0f4cb3f8029236ee8255012a4eb3c1ff89c1c07e0428a02d1c9c1e24610833a356e704417c5291c157020d24e030833a356c1c3610c105c3a2e19769c05148a5105fe3f3d43a96f793468081305c5463ba1ff89bae85d405d50311c0c480b9b05cf819101ff6cdf0079b3260899e9326a15b40bff031c21c291c2c8e1743862356c1abc06b00358835681b7406e906eb81c001bfc06e007038367c0ad8480a1ffe073664c14d77a64d07658200a17151ffe4d7526c1b36450a8c0a8e05d581030103605ce02e801cf19b7e891f048f137001e4cc982076bb3499485637aa17fec74618ee8b8646f5237ad0dec8dee46f7a356c1abc06b00358835980d980daa06eb81c001c3606b607070385c0d7407040371123e09b24054166d122ffc8d46187a1e4cc982076ba2b6810f693334435226d808bc04d6029011d9112f409c603170874c31c5362063bc3ffc9b0c0b86437b289d10d600e6b46cf1361e6c2c660432442ffd8495341883ac3ba9930535460ffc0fff03c603ebc1d0c912666bd334180df135da0ffc079966b79335664d535c121941ff81ffe4d4b26b68cf0c74342fecfd9c1ff893041e660b8a8c7747ff935581cd62274147e09875170e8b7b083aa19211ab60e1e438101ac00df4192448a70f71d0c3c8c3e45ed125ba6a8212f893041076130eb349c3b2441d8170ca61d669a22ffc775410050b8a87fe07ff82eac1f5e840c039e334ac1e4c8bff269a02e19123e197b083aa15051ab60d6f03810e4f510f689b6187d0dea437b237b91ab606b003588386c1c2e07049a5104be24c11349e64d51a9030f44d94906c2e19145534720a9205a27d7d0c774240236191ab628c3438113dea6841342409008d8646c3a356c1abc0d6f06df01bf80e0406f4063ba2df925ba9981032a0150599c430ee123c483616f44cb509010d5b8ecf0a2a08afb33f10d80ccb4035801b800dec3d49170f1210446f237b9090806b1035d087e8f7f854182910541863ba1ff81ffe4cd546470323c0e640ec607fda1d110cb40b56266fb33952182425a21820b8645154ce184db087b883f84e78906c2b6899b210c105c3a2db9226c1bca21820b874487828a8a21c1ff81ffe4cc74215023f811fe0e27438c01c881cbc87311b4aa1968446afa060ffc0fff2660a40450cb410811d0d0fff17f3932ed1cec8a2a0813141083ff03ffc994a0e670743332b9fe0503ac63bc35f90d808d5b03580386c0deced3a16ac0a2a08a7289d0517c286b437c2356c1afd31ee99393276121e087e4857a1ae118540d5e06ff26bc85ab4c7283ff0f0ac75fc1ff81ffe0772476f01da81dae0ee7039a219680b1906c60a52424e1ffe092e0497873483ff03ffc99060772477381db10e68865a02c543aa83ff03ffc98f20e8643a2039e90cb4058a874b121009cf046e83ff07e4498e20ffb03f0216a824580a2a2891065a05ab028a821820b874906a41fc26ca1445090107fe07ff03ffc0fec0fef43fc01fe40e540e56075b03adc1e1e07c207c303e981f4e0fdb03f701d011dbe8496032c029691ffc498342c282c5c0b1207de47e532b3897fe85f11a2e217c81a748d3f4515032dc0cc2068a033006cd894d44c3903d721432616530149860cb0165d506849981805414d65330488b0431dd974e852008319a0a863bb29b0980a4c24258084e200900a52435a74c0c2607214e098381388024032f3523a6627e9824048046c32356c1ade0d7e06db81c080e1418fb148d4bcb65e6a356c0df12f3e974ecbaa0a830dbe43702356c0d600d86036012f34240431dd1ab48d5f46ad81ac01c3d29ce973e0a2a063bb2ef90a704be30240236190d8886c646ad81ac01acc0d6f06bf036dc0e04070a06af81be80e2008de4237245380c7489ef0324263a8523431dd97aa0648470da38791ab606b006b7835f81b6e0d5f02372634c3414291a9602cbcb46ad835680df04bcd4d06a4538d6cc10051ffc645a1ade0d7e06db836f80e04070a046f211b931f608bb0523221dd08a098620b8a8c7765d3b2ea80a82999b46df21b810dc2865206ad81ac00d6206f80d01a385c0e08114e0c7e22efc31d431dd14ae0ca733170c774831831dd1afc0dbe023721505091c5f5e0800840147ff0168496020a2a0cfc216a00aa4068a468b234690fd48cb7065d019840a920cb6066d033d80cfc0cff068381a441a740d4f0663019a00ce20cfb069701a840cf41b360d9d213c8963e09de11218a4a90f4a8520259a92cbd088804500209220dc0812cb4446ad836181b1e0de7024023ff833f085a80345234591a3485be03f521548196e0cba033081524196c0cda067b019f80d220d3a06a7819a00ce20cfb069701a840cf41b360d9d213c8963e292a512181e950a544b2f446b049082e223ff81ade0dbe043ba1505085c0a470527810591ed684a202e6212c80c6227fe1ab48d5f46ad81ac01b7c06c42fc90c7765958150514ac5f621b7c86e04370a356c0d6006b106ad036180d8006ba02402634c2364100114b48c7747ff014d014d4052e0298828581ed6caf4429c014801e7ecafb02660cf4c08128837258012c040c908e1b43882356c1acc0d7e03630120108bc11b20c9873f608a008d6027b098602ec12be6510c85b9951f0c7746db0386c141c8c660c9104004200a237d95aa4adc023b32ba10888045019f8a104910bcebe295c48d5b06c3012010a50045e2f010d7e06df011b10a82848e0c681eff87ff012280b720480654c836198c0e1e961ab48d5f46ad81ac01b7c06c41a0285418200229691ffc04812534a14240a680a6a0297014c40a180a1603d723dad0a424a8642d0816a0946207ea42a9067e10a92068a468b23469196e0cba0330832d819b40ce6067b019f80d220d3a06a7819a019f60d2e0350819e8366c101542dc92a440812ca93079fb2a640f4a8a4f251a0541863b221bc3f060afe4d9a2184251b52a3c0998cf4e086c08b612370400443787e0c44b41b345c0601025182c085f13571f1c46bf235fd0d8086c246ad835780d600d66037c01c001bfc06b903700381c1c3405414f768293e538c192135946afe229c0639431d2874c511030ea0b424a3133bd05a194634a2e42d0928c494c01b360cef213c80a24052194bb0cb6465b81a28cfc431d91ffc29844baf103b00aa441cb4345234590b500cb7065d01fa919b40cff068381a601a740d4f0334034b80d420549080aa2778448605b903d2b28d00a828a47052783dad116e09fe42d030c100c601b344643a2d98de741b850d6206ba3ddb0ffe05f3017c8ddc431dd1ffc49d242f88d1711a748d3b434f234f91a7e8a2a065b832e80cbc0cbf033081a080d140664033701aa40d020660080aa6cd8942649ce0f5d0ffe24fc0277c941c4a051e7f0a5a451b81278773889e64312811100c7498cb11bd040047ff127590888089f03f52152493ca09ea425001025154e05a2158f0ffe24f5127d093e23cfe14b484e9051bbd1987ff0219c93ac8444044f81fa993cb277a080084a0201b81025154e666618ec86250627818e9190e870a432618c6852d231d913d68a3a0643a193010ee98c61adf08de436021ac00d727bb614540c7764c3927053e38852106bf21b010d848d5b0358035981c3606e0070d015053e1e18e61ffc07ae42e2a31dd1ffc49ab4d9b232d9196e068a24d681fa9113e08de46bf28a1d1ab60b9a070d864c0324415240b444a1208008ffe0cef2658c1e7ec1b01465a5a214e9e28b40677233bd202a8cb7065d021bc0d220cc624c901fa90a92056445538102510be4b3e113e08de42a9016e4450e8564457d217900adc0ade056f93cb8d09a356c1ade0d7e3df935ad74030a5a43ff03ff81ffe0462050d925090a800a7b053f1251892c007f607f703fbd0ff007f9039503ad81d6e0f0f03c401f081f0c0fa607d383f6c0fdc07404493824a80900a8be47ff48d183ff03ffc125e04940495839981cce0e6a073581ce81cec0e77039e039f81cfe074103a103a191d0e0744071301201517c858a073d210a62f9c3ff81ffe0e2744978e568200a1ff81ffc0fff2497a1038103c08fe047f8389d1cac8e5b072f21cc8612c34c41b4aa1968446aff02080088df43ff03ff81ffe48e7420281018101c0856042b8216811d40e26471781c780e420e4f03952395c0e58072e472f81cc009dc065a02c60fc1d0be2490f421490ea8723d23dd0b42490a21d48fab0723c16a40c6c05a60723a89d01c9cb5ae02a481c9583968586034523459196e0cba034881a407d5efb8216f4160a17fc114e4723a1be10df48b4706ad81ac01bd40e1e05c32ed3816de07255f70242120e5c1ff81ffc0fff245e81fd81fdc0fef43fc01fe41d6c0eb7078781e200f840f8607d303e9c1fb607ee03a02d34491968585058b816240fbc8fca4214c59687ff123041ffc48c0646282d1e461c17c40cb0e806367486585a3b042903ef2196017fce8060ffc0fff245aa3f991cfe865a02c6013b97f3c10050b8a87fe07ff921b90a84054502a302a380ea40ea703bf01ee81eee07d107d581f581f5e87da07db01cf10cb4058c0277121c4912c85a102d4816980f98c8941f3d4884244487cca3b40ffdc1f36c88c07a3b1898696a417b448706160fb5241a06ebc2d1c8c4c3bcb20e591a7c7cdc2ff818ee8acf43732373d1ab606b006c30386c0dec0e0705c3a2e196e0e3c4d5da7018790ca808ee5187042903e6216a48b1431dd0ffc0fff23db228ac0a300519028d03a780ea0077c077d83dd80f8207c503e303e3d0f940f96023c839d96998065a02c6121050b4248514214816a47bd416a40b4c0f7a47bfb1898696a47d720bd91da07fee224303df23d190c2c482b63b4861ea41191d9d1efe8d5b06d501be08f720f7a4214816908ed03ff703df320a828208a26028801ea90f64c82b07a32d754cd341858272c2b681b7e86e246af035980de40def8eb547ea63de120090be20619240c01ea9229c8a26037c2951ca08413c817fc114e45fb03de90df08d5b06b7836581b4c0dbe0a08214400f64c5b007a3218580f7ca8cb03ce213712da4256a8ffec7b823130f7aa3dc03de911be8b471de59072c0f7c861607a32a2ac516828ac18690ebe508ec846a5aa081118282087aa62ca86e0a3de11f5c0c3c870243822356c0d620daa037c01b848f72141047bd22d1c8c4c051003d92981409ca3d1a15b405f105ff03de9168e3bcb20e5845390bec07be437c21be50df48d5b06af01ac01b7c0dab037201bb01bac141042b601440514807b253028f46821483de917fd1ee2209a04015d01385e8200a17150ffc0fff234da1260126e049c049d03a3c0e920efa077f01e180f140f1603c623c6c0f1c0817040d02e780ba20e6b5a64019680b18477c42148e7b50f00865c465da32e80cbc0cfe067b816a415b40bfe23bfb0a507a3c061e461f218388d8a3c126352237ad0a200d5e077b237f88eb2306e264610701d98061ea3a921684779636bb02d4816980f008f0763b4118987fee417b03c12890c8e6c0eef430b0187909c8982b0e0505868b2f0ada0378837aa3ad42b6818768e064382235780d620da70379037b882d40b6e170f0a5a463ba1338132e06484615918d8777c31dd15b4474a45a382d180f008f0745ff46da856d0ef2c6d7646e00783affdc82f64736238e2386d1ab60da606f501bf80e040b875e26a30f9121e048870c10400452d217c417fc224303c023bbd0a9241cb206f24b300aca87824204a15440c2c0448025105445098cc05d0217029ac63b8041653be0469a388237b90d620704030f31bc80f00c62611219072c1dde86160f050b8745c322dbc8e128d5b03810f04830f4237d1b543b4e03c1314a10a720a26028801de51dec8449022c811a10cd48cb7066d0339861a446f3023b31334138c3bbe0902ec4618ee8ada06f5237ad0dec8dee46ad835780d6006b106e3837181b9e070402a801879159e92d2156f0c77456d11b110be2345c03c02f47885280c3e430f31b147824c6a446f5237ad0a72051006ad835781af60d8f06ff01180611c8654060da12420d751af463bc31dd8d448bfe1e8f10a500c3cc6ac470da1c390e208d5b06af035981bd40dab038081b18170e8b8645b58195009008b7a048f9256863bb1a910a203541077b21164858611521ddf0c77489d063983c03072c0f04906746ad8386c2182ed3a0ffc0fff2341a21fc0e900e9f075301d641d76075e075fa1d881d8c0e67432d0163009dc3fc045ff03aa908520b471e240da4c3ab429690ffc0fff22d7839981cd4073a073b839f80e820742074323a1c0e88065a231ca10a4084839ed473d232d90cb88cbb465f21628196e0cba032f032fc0cd40670067381a100cdc0681186902ff80b523f07453d0275809d80e6f4737317551ffe0b461ea281ce113bc46440c9221ac00dec0e1e1da702e1d170c8e7b42d902dbc899a44cf20db0c7747ff831788c660739463383198312485c5463ba18b0f95518350be246128c6104e8029202578270429690a48095e13ff0fff22f98fc1d139c0a7a04eb013b01cde8e6e6312a2d1dcd6429691ffe0e7a630981cf98bdc434f214a01ce10e728639424f0149012bc0459062f013092668140a168d125e1ffe05a11b5d8d1700b5239ea1ffe45ed039c317cc8bfa85a98c0d0a4f4a910fff05ff117b87e0e873e44e70275809d80b468bed0fff073d22d1c82d289ce04eb013b01cde8e6e61dab8a487ff816140b14284462cb0e7a85ff433c852d23ffc8b920e7a42c5016a417fc3f07453d0275809d80e6f47372a2ac2d10a74f0677233bd51640cb7065d0341c0ce245cd039f30a50869e0639439ca31780a48095e3bd104491e442e9610860f1aa0ab845c022e12161a2cb431dd1c3619880c91284405a3c16987ff8275809d80e6f47372a2ac2d10a74f06772a2c8196e30d222d80f221111e0b47617d0b474c0b07fe22c9216143f22a83814222163008520ffa075f03c5c1f1c0fae03fd459685130316831c4386d0e208d5b06b3037a80d8c29850b830c573e5505a4788d0b47787706b0070bb93f86af1f6d832c8171518ee87fe211d115908abe85a122ac81ff88b0407e047df912e176a6c10218ef07fe22bf23fd917fd12e20ffc4572225c02d181faec577453d33cca24582e196d82c50c06adc50fa2b2a13b80ffc0b4607ebb13250df086fa46ad81ac01bd406c4070f37078834c4c983ff01e241e2e8f1a225c8eff82e2a31dd0ffc44b7421211551188e062407fda1f8909dd0eb60ffc454f43aa23ae889723afa0ffc44c522791130c0ffc4505225c03eb80fe407e05cf6a32d90cb88cbb465b832e80cbc066a03380339c0cdc30d203ff1148420fe106746ad8386c8a62c52d88cb448b05c322e1d769d14a20ffc0a26028803d7d6dc83dba18eeb08e4653041d50c72bd494bbe8e17846fa1ff814f409d702751122c0f4287a645c322e1d16de05b222861143d1ab60e1b1b608ed3a269c17150dcc070a89070c77437c21be91ab606b0038503879b97c1ff889fcc4c94834a13b81f5c07f289f90fba07cb8e7b5196c865c465da32dc1974065e03380339c0cdd13c20ffc07c4898307fe1869113a80fc08fbf027735ad846fa1ff8898c0ff62264a1be10df4906946ad81ac013ae04ea06f501b101c3c07a143d322e19170ebb4e1b8382dbc0b640fce47ebb133408ecb3e004473c99852d21498115c086f123705c542fc02fe82eb413ba1d941ff8897e8ff6427737af87c7312e43de41ff80b5207e04277112e10c6c880a09dd0eaa09dd0f160ffc43c042f8911f5139c0a7a04eb813a809dc07a143d323fe81ff60ebe07c703eb80fe407fa07fb01f810b5207fe224582e1d892e0fd7614a0db050c748d5b059781b9856b410017fee361320bd912380812844802a6024f9aa64171108b0095f882f05c546f521bd91ab606b0037c0373c1c2e056a456b218e90c7285e205ef05d683ff10f1067fe43cb07fd83e381f5c07f203fd03fd80fc085a9220a01ff86d764429083f8419d1ab606d006d50371c1c36446307eba4305b83c1001080285c543ff0ffdc82f60409441b811600824b3b822220ed38888c0468620ea1124095c04b104af90a851ebe8f6e43d32e309149e0ab745ed90e68f17419a9229b10f2080286f646f721ac00d620dcf035d0e1d056b417110ffc0b8645c3aed3816de05b207e7215580b40859e45e58f1e1175e05da02ec02a5c66fa888e16570ada06ad2357d1ab606b006b781bc41bd406c4070f02e1d6e0e42ae14b485c44234211a5111c0a6b193b213090bb4cbda0800840203ff04304170c8b8745b7816c888120fd7483436c1852d21ff80b1c044802a6105ec87e6046a42342ec0814cc04591b8b83db9165685100312818e90e1490af46ad816f21ee4171118ec866a466b232dc19740cda034c033181a5c0d4e186902cad0bb03c7842f302f2c0b40b1dc442f0cfa578cc0c960c550a5a43ff011a908d0bb020533011646e2e0f6e4595a14400c4a063a470ba1ac020ea86e07a9305c5463bb0f15188e062421d687e29bd7bfc083ff03ae81d7c87617f8143a4427710ee91f5407d921d50f97a1db230fc0ff843aa0fc343b3875128ab145a347ea1d88debe1d54171518ee8c47031202ff80b52115518dd3fc04834904d83f103efc6b5aee6e17fcff020ffc0ffa07fd83af81f1c0fae03f901fe81fec43980fc10520028733bb82e2a1ff80b52438142fc02fe80bac86f8437d2356c0d600dea0362038786e0e0fd74834affdc139c04ea2121a131512be1e9a08008a5a43ff0daec85a2433b4457011641edc851021a783f5d7fee417b1b8510d1d448642430204a1e990a9810c105c3a16c886a20f5f61b1011a914cc0a6b1496c31782e2231d90cd48cd6465b832e819b40ceb0697035382136896b4595a21780b8c062a464b33e98ac401281a3ec171518eec294031d218e518ae0c6606339f2a8200229697fee417b0262a131108128a6b02990209c67d2c7728528e4fe08008a5a43ff0cee885dc866a466b219b151560cb7065d032fc0f4c8cb6066d033ac19fe0d07034c0353c1a0c06a1033c813a8081290c105c322dbc862c42d72171013151ebe8f6e57f9813a484a81e8614b485c461820173112d684a20263214c88610888f04f3227ad09fc06286e8907fe07afa2778144d0c060b8885e802f485a0846fa171118ec87fe025901731153404a2202e811d979368c5e0318018e5190ec294030503f5d0c4c2eea08008a5a4234a11a151580a6b04930c349203e8cda420a032dde46c29690cd4866c465b832fc19fe0d07033c82778098a8a5e13fd04005a6f810250940088f135104c4820021ff80804045819dd10a3c1fae8b1a214a0e4fc1ebec2a6215090b047b74a2ac5164cea60b88c2b5431881731094204c44677219e5196e0cbf066d019b18a2c29698556866a4336232dc197e0d07033c8140914bc1316697a3145459fa336d19741a660b8a8510031d218e518af0a5e0b8885c543ff012c412cc0f6e42e621440175c063946330319c21a8175a0e148e1746ad81ac00decdb0614b487fe1ffb85b500f4c84ea213d811a508d08a6b186921124098ab06707afa12c40f428a2602900ceec7b741ff80cd48cd6465b832e819fe0d07034c01a881a9e0d062131212c479188f6e44ef86fdc0a2007a159dda28d80a400f5f4224812844f3429690ffc04c54262213a414bc053203d0b09201edc89df02881094c1ebe8520677705c4463b2cf3d09420c4f02e62321d155e0c5f02d0219402f54171113fc850244ef218c49d041ff8139c09d7027501319098a87a143d3212c1c0641ff80ab804292112a275c09d404ee07fd03af81e2e0f8e07d701fc80ff407a143d322d1c735828ab13a78a2c9de2410010b8887fe2109a126409340789078ba3c687f8085f10262219e90cc20d1a05a39072c75ec1e06080085c4607a307c9150c0a8702a201d440f720f9f07d501f647ea085f105a3815950d148d164346232dc19740cbf066d01a440d20066c1869011a983ea3af61f3508df42c30b7d9fa0431d983d08c3f063f819000ec007fc1fe0217c4168efa1618ecc1db4603019040c84075c07fb8ff010be20b471de59072c75ec3f2e080088df60e52110008820eba03b08ff010be20b470234219b1197e068c1d7b03aad0b0cb59a836885f11a2e234e90d3c8d3f465b819780cc2066a033701980168e08df452d2a2b0836c8472047302499a55c429c20a6f2b6835087c403e48d6b5fe04296909d2abb21bd48dee46ad81ac41b0c06ba682708df463b3066d0b5c0b5e05af83f7c0fe80474031f02d1c77043af61f8f0c7760aea168482f28646020022969696a3bcb02d303f690a923ff70966103790aca928402a881fa182f6040951218112009440f4f602e813190c2c0a6b0a88aebdd085c9df6196cb4dd761705c5463baa32482d28c0e0304042910e048e0646ad835781b0c0da702402d3010a447ba6080088df452d2171181f0b5ab420102a580b0c279e456725db5a22c100182588402054b048f0826a414c1fe02f94d76a6914e437c21be91ab606b006f501b114c34171518ee8c47031202d1c77963ebe206f2128880ba112645b7904350a200a2603dc21ec508b226052033a223c196e3fc97fd541032098a1fa1168efa3618eebfc048a721be167901bea0b8a8c7745a38d2d4822a85d20607018202148a8c90381238190e088d5b06af01ac41b0c0da706f701201170e84880f74b4c082e2a31dd81f08c470312104300f70851008aa8638820021164677434f40204a10f96a8206b94c82863885bd112688a721be10df48d5b0358037a80d880e1e05c3a425c5c34d6ad080085861a17199383ff03fe81d7c0f8e07d701fc80ff440e5815b05862edb0d8643632356c1acc0dea03883b4d82d08e6b06a8840bb606ca2a58094405c45a5a8ef2c0b9885540acb40bb454b1017414b487fe1de584a10269a856542d3015501faebff702240131914d604e802352c7700cd48cd65a38acee0196e0cba2033a3318166e041645738594820021ff808128cb6465da32dc0cbc066a03370c34808d2846a5b85016987ebd00d5168e39ac0200301fd12fc4013465b819a80ce8068a068f9022054b48586204da20fc697e4776080088df42e22102519768660432f019840cdc068e069f8c34815ae04694235222b86e062abc200c101f820021711152c041402510159508d485e91b7930d282002171180b88402054b0ef2c2508056542f49017480e234711a3ea405da3f4296908b2095e089322dbc80ce8cb70335033b8695211a611be8a5a47ff8199819b40ce6021c8c34808ec85251237085e60f90400602b21078107e33af19dd34a88200229690b888409465b2197119768cbe465b832e80cbc0cbf0335033b80cec06990337034ac098cb0d20274011a508d484591b85025ad163405e802f482ced16de449a094004a126e13ff545a39004d196e066a033a033b81a3e39ac02002237d14b485c44262a13a414d6046a420a0477408128cbb432f019b80d1c28ac1c4f011d96e060ad7048301208094c854a05db8aef865b033680d280698069d0c34868b84002058d017117796112645b78b1a458e0a72c42512cd38200217110a923c904336232fc0d18056545550155043dc102619dcb13a792f0b471b5d8d17009888cee433ca32dc197e0cb6066d019b1a564100111bebfd85a2e234e90d3c8d3f5d94232dc0cbc06610457811580cc4066e03300102526c411da080088df4262233b90cf28cb7065f832d819b4066c18690e96108cc847004579364852d219a819dc06820263229ac0a64046644fd89e68200217111ffe3f501f83a126409340e2e038c03a380e900ef703c20201c1cd4892f1bde03bfd7f543fa742d082d1dfc9c2969143628d11d8f08df5fca22d581d8e84291d7b01e050b4c0f0642a48faf90d14868c465b832fc19b4066c18690a2b1d81cfe48292e3b1e08c404291d7b01e050b0c3d1f05c3a2e190b640b6f046fa29691ffe05521fb6afdc07d7c868a434623469196e0cbf03308199819b406910336019e8515804c2423b213a009020438689d0ade056f8d9d9ae6cfd807d7c8549078322dac20ea8d5b06b781c08187c861e430481839de8c29691ffe068a434623469196e0cbf0330819980d22066c033d0b7d87dc084c2427404388200217111ffe0a860543815100e40072203a883a980f720f9f073ba24bc6f783f3d1f2f0476424102418575c237d7e143f251f93a2d580b4c0ed643e7210a475ec0f9a42c30faf90d14868c465b832fc19b4069103360c3485becec0e7a3e3c8e7e430a5a42848286c63623b5a11bebf084231010a475ec0f9a42c302b1d0d148d164346232dc19740cbf066d01a440d20066c18690b7d815d6846a4241047682d082d1c292e3b5a080088df47ff8fa9d080a042a042b0215c0858085a0475038990e280e57072f824bc6f780e475f6e0fbb1168e3eec42148f47c170e8b8645b7beeb8a4b8e2b9f6f81c950b0c05521f7021a450d248cb7065d01a281a76f0e20b0c41fa6d4035bb1ad934d3852d216847d540b560715a10a40b4c0e4e42a48faf568b88d3a469da32dc19740cfa0345033f87d7c07255ad7038dd09d23b4f052d230f90c3c8609169ca296c26a416198454fab1771035ae0392a16180aa41284434523459196e0cba034881a4015f48aeb45b7816c82e14296969a438de14b48a1b05ab0e2b863b23ffc7d028c7f032001cc40ec007620743a24bc6f7807e15f462168467fe3e9658dbbe959f4a02d587734118808523af602d303f3d0fd885491de59284852d2fa0908c40a1b021482d1c67fe3af607e7a1619de9c525c773429691ffe3cad07330399c0e740e7e03a08389c7cce8509050d814300e688738449702d5851f82274145f0a1ad29300b875ef30f7b03e3812021ffe3dde07372e52877103e5f424a024ac2404f93d0b4205a907ff839e90b4c073e42a48f95416ac1cd208c404291a5a8ef2c68b812846b570fff0a4c02e1d170c85b205b78f7c40e68be415f2202d1c73d43ffc168c3e0e0e7d3dfc5efea29691ffe0a2602880d7b00e708739473daf8380e7c84491c15011647c56b9ed465b29f8d196e049203353d419aa08cee008d0866a465b8336819cc0d4f18690f87d11dc3da5789b0400452d231d9090084810836aa30d0a4a064c048da321d086c0a3a06278102513d6882b165705c55e8f0db056e0e8c3e430f2356c1c3c860c037301c280d6006fa02eb22f6c17b41996159f0fff7bf50fff1efc039e90852f7d6798428fc1af63da687ff839e975ec3c471cf73def45153de685150a3f07bd48b7a7b4d28c90908048087ff828a87b908b6b14c4241d5123c0d5b046da1c280b3018ea14b484ce02748f65909220a661ee3216841ffe3d1f05c3a2e197b98073445a301cf9168e3d9a1cf50fff05150a3f07b8e3d370e7d0b6b7a4d0fff1ecb852607a3e0b8745c32f6e06c3c869e432f019b861a4073445153d8287ff8f4c00e68b0d2466d219b9196e065e0335033b80d040cbb1cf68ebd87b34073e5ed20a3f07a92f14a44ea1c0a1ffe0a26028801ce10e72849e02248130913cc89fb08d105c5463ba2b69e8043ffdec843ffc7a5e073e5ec5a16847a0c0b5602d481cd11cf4bd3b6c653d060a4c0f5907a6e0fff1ebf01cd114543d1f05c3211b92420091e517f04621b098f5b86c3c855c1e8f82e1d170cbd725d7bac7706750bfc611bebaf74335232ddeb5c1a79675e865e76a93af6066d0a2f851f83d49023b21228240429697a6e3d3b5e6082e1d170cbd3c5cf6a1090196c8cbb465b819780cd4067003370f504517c28fc1b188f5240900848a19f0041b5111c0a3b67e30c77447701220211ca30e14b48a3702248c2bd9fdc3ffc144c0510039c2db9039cc3ffde98c3ffc1cf4b61e485d9b3687ff8f47c7a6605a21cf50fff05a301cd11454db1a7a1285a11e83052601ffe3cc2073d22d1c79ac1cd220ea8d5b14c42d0601b6e091f052305419b543b5d838121c111ab606b106f736c18200234e90d3c8d3f465b819780cc20cee067d033dc0cc004c244af012c4099833d3081305a61e690f40d14f604940495a8bf8a4c0f3b87984d87a6d828d5b037f01c080e140c3e430f2a2201836bc12432a031b90c748b9a0387214401abc070818d508df452d234e90d3c8cb7032f019c00cdc3cd84515089d04c3aa98845c3a1228123c05b2023b2236d147604300222090787ff8daec39a428a84c3a846e448f298887ff8f33179703cc2073d21589d97c3ffc798c85a505a7039e908521cd21ffe3cb81e610b66c73d4dc911bd486f646f72356c0d6006b1037c0373c0e08dbea1ffe092e024a024ac0e6884804214836190d88b6ff1cf5051211bd0401452d224bc78543c0b443f83a7c0eb20ebb040b023bc11ec3c2b42310286c786ef20a086005b4120f0a5a42928500852d228ec483c33b90cf28cb7065f832d819b4066c023522239d7fc16c85c3c33b8263410010b888cb6069d2fe8852d25a21093c0a370677255f4677c31dd78cabc6b5e370ed74170e8b8645a38a30d78b63aaa0b8887fe677f0400446fa32d8198e0cda0204a11d9086c4bbe6d500b8642de374b85a30eaf852d2c34874b0851c67e304a0082d35c0063ba1d5978900eaa5dae82e1d170cbc525ba5a1950194c061e4703a1ac01b9e0e17063722cbc56b42b68789a8e0646af01bc85b742b680c3cbc1245b72ec3070dc10a40b0cf0ee0a923c3f42f902f9868b89b344553b4598bb688dfd159c9e37760536bb1de58154868b8159a0b4205a902d303aa91d5e842902a48daec77963af61a2e04a103ab4a3443a3411e011ee369546b7a1ae10d728d765b500cf981ab60d5e0358035981bce0700070d837f81c2e0705061f21879511014de10e9bc0e863ba42405c34169425ba49b218dc85a6096e926d852d2def0780085a11e022286c168eee6e780494970e8b14971cf43bfc9dfc0efe473d028d103b481dc00edced5651a21d16080088df452d2171108c40a1b1dcda10a475ec3be14220011040eb80eab4234216180cd4866c465b832fc1a74068c1a2e1766863b2ef0d0c82064207e5a161821823bd708380ecf030f416981fac85521de5bb5682a90ef2c2b3415f10d22887b465b810b81a3e2bba0d14868c465b832fc196c0cda03360c349d7cc237d18ecbb97428b028b8145e0c7a07bda16186cec0400452d23cdd60f484e91a2e217c817cc0d3a469fa32dc0cc20cfa034101a980cc033d30204a2a9c3668854907bf218a40b4c3b9c03d4a2898531088ee6831049e13cf07bc03aa03ee81f7ced5611be8c765daaa16b816bc08e6023a0ee3851a21dba08c43b8345a383ee967980b460fd30dea46f72356c0d6207047357367676e9058614092d1711a748d3b469fa32dc19740661034501a640cc0ed621ab4b4db76730a5a479f213a46f780fba5796a10a468b88d3a469da1a791a7e8cb7065d019780cc23af6034501a640cdc0660082821619dac437b90d620704061f2ec8430f4100158d2c26a0a922b1e20e0ed320cdce816168e0b460fb9091e048f9ffe9ae92d36863ba41505c3430f90c3c860903070a34414b4baf51ae003b696cec37bc03b3213a4767a85a176673b1e063ba2e190ca8420a1abe86b24358035981c3c0df77283076c42c30ecad677cdbc063bc17c817cc0abf02b09b3482f902f98374eac1a1a74869e465b819780cd4066e1869046686f52ec791ab6e6ae1bd48deb437b2356c1abc06b003800386c1bfc0e170a6f0a22043a631ba15b40b8745c322db920ea8d5b0de308df465b232ed196e065e0335019b861a4233008ed0400452d21249d7dc100111beb0d2023b211a95608c1b26d7a1002106e102663b811a60af2da4e14b4b6761ae00def07502842902120213873da8fb7479da32d90cb88cbb465f213a4196e0cba032f032fc0cd40670067d0343c1a3e0cfe034c819b819ee06a906958c34875483ac35d65212282162bace02d307dc9d0ca2898115c1f100f5908df452d2cf8008ec8a3b02d3095a43ee4237d14b4bab042450cf8008ecba96451d8231c120c088e04d5a2c68127e0a9b0577a15e10af40af60b3d08df4858a120474a8047643ee288090a200a2607b3a1eb108ac7c4214b485a102328ea5944048510051303d9d0f58849e051b826990998886f712d08df452d231d967c00476451d813511356890742662e0310b6405b404df01790170e8c8746f5219301ab607000c313a3a42d08e9f4168e3cee14b484e905a38e99d091408df452d288090a200a2607b3a1eb1093c0a371d128e829196e0cda1869011d9088c045908cd0a5a4858a120444048510051303d9d0f58849e051b8e89474a807dc42248e8b011beb0d2023b211582334c2a816d6087e45c3a10c809080dea49f6a356c1bb62c6e11be8a5a424f028dc2d1098624677233bd4e9e28b2065b832e808ec8cf6067d810c0fd54e6b414b48f3b42748880914b48510051303d9d0f58849e051b8e894628a8cda466f232dc197e0cee067d019f1d0e419a919ac866c465b832e8197e0cf6067d819e4134c84c244af04cc863ba880444e8087e4487817090ca8108105bf2379d0de88d5b06af01c280df2455219dc0cfa0261226ad0962cf8211beb6131b5734598205388c83ff03ff81ffe07f607f703fbd0ff0072a072b03ad81d6e0f0f03e103e981fb607405cf6229ec124e092a517f31c10801395344770120473ce85094405040147ff0e6d41dbe92e507972d9d81e7eb9d503ef2e0f9081404320b6f021f91aec8d660382928082ae041c01ffc0c3e5ae0018241f9485861ce126cd9196c8660465b819840d140d3f1a2e052b50b4267e27380851244050a5a47ff01eb9093c0a371cdca1684a56c677968b89d1642a4110787ff0e6287352855c1ca8ad9d86b800b4714c22daeda2e41be01c36e5061ffc07de5ca803cb908028a5a47ff0e0f9081408261bbe810c86f128f3f443f213a41ade86b946bb2da801ab606b006b303f290df00dcf070b81c14187c94dd42d0b8c482002100511be8a5a42e223ff815b4395503ef2e5401e5cb83e4212021380814377d0219010256f128f3f443f21971197686604307013a41ade86b846bb2da801974065e03308356c1abc0d6607e5233f80cdc0d3f070d837f80e0a04764a6f030f90f4a8526043781389096005cc45d70c1b87ff010a5ca8c3ff8729c30c01e5d0ffe1bd587de8200a12f87252840a72790d86436221b191ab606b006b301c080df40710061f2db8830f4289818b418ea15b4d9461ffc377c42450d700087c8fca46b7a356c1b0c389b1c95ae4b90852383e0fbd0ffe1c4f0e0903ef43ff82dac3b7e14b48ffe1c91a1424143614421dbf0ffe1c900517c76fc1001080288df452d23ff82162848a1ae003f2971e284290212021380fbc84095c2f232d91976b77d065b819781e7e8cfa0337013a467c004765c4a828ec714eb8c206ad81be01c36387b02e2a3ff8187c861e4304826ad7036380c43d7217900bac8a26227d040147ff0e2780fbcb85e5bbe8e254714e8d5b06ed81be0163638d342d082d1826aa87ea46e72373d0a9c0d5e035801bb81bfc06b90703821f9187c882e14440b368200a29691ffc389e03ef2e179104c377d079fa13a4712a38a746ad8e30870f6061e430738bb8200a385d0e1886b0035881ae40dd0e1d608008a5a47ff01be01c3614de03d2a4acd0a203541051303dad081287ae44af0149010dc049e026124640271410051ade06e670eb040053a78c19c5fe20409586911dc85a38d2d468b89e7a14b48ffe02848286c27fe3b7e267e296a0b8a843e46b7a35d96d400d5b06b30371c0e0a4c620b8ab87e48380187917b63784423c8e20d0b4a4eee087c8d6f49362356c0b00ddfa0802b873061f2381d0e0a86b006b30373c1aec0569420c087e8200a171518ee8ada021f21ae10d728d5e03580369c1bfc0dcf02b4a10600bc0041a1c2fa14600a3409b71837377d413f0401463ba3ff8707c8f86423c811f00c8a21b75c23216946ed604125c278449c2b541564087c8d6f435d2356c0d620de706f702df85c3441c00c3c843e46b7ae0dd24d88d5b02c012c887ff0def00fec07f8078783e9870483cba0b8a8ada035c21ae51abc06b006e30373c0ad285e00aa10a5a424f028dc4f5c10010d04b69b465b81090109c803620e00c3e430f218246f7ab7d81bbe2d70020d0e06a29e6296a14b48ffe036b036d80df00700070d8db8829bc0f3f50e981e9509d23808087d040042e2224fc127c42f6080285c5463ba1ae10d728d5e035801af01b1c06f206ff0373c1c2e14dd5bec815a517b604220423017590c308bae06550455114b48ffe056d0142414ec0a26027801eb90a10049e051b83dad0a480b4f02db043981ffc0edf4453811640912b6f742171fa89be285c582e2a4cf0087cb5c006b7a1ae10d72b3e606ad835780d600d8f03800386c1bfc0dcf0a6f0df100ad285e0413f040142e2a31dd17b60422030c232a8248440a8200c10f91ade86b946bb2356c0d600d66037c0373c0e0a0c3e430f216a4a6ec3ff81fdc90a44497907087ff03ffc0c0037a447f721d09125ed00e1ffc0fff1bcc8de510ea00efb07c3239d9125e043e428a124287ff03ffc0fdc8e7f4497afe787ff03ffc6ec80eb703c401d0161808a7b0493824a9b9fc449c2b4c18790e048d5b06c305c602404171517b6043e46b7ada801ab60dc7156f33e62da50ada0240236190d8886c646ad81ac01acc0d6b06b781c080df40710043f230f90c3cb6e210d50d5a43592356c1acc06e60381037ddb7d410050b8a8fff1bada24dc09380e6b44978408c264c10051ffe3743440b023bc11ec0e6744978db800a28372e063ba16a40c728b864653031dd518686485b500da8d1c36b4db684d0b1a167d3736424a024ac14f6048046c321b111ab606b006cd81c080df4dc960a28a19e18eeb6e002d48145048c20b865b97051fc31cc1c291c2e870c46ad81ac00d6206f807038367c6da630fa0b4a36c145c3a2e191ab60b6b037301c08187c861e49c2253754c9edc16080088df434b234bd196e065e065b033680ce40409423b2c34810bccfc6118c08c7044731dc82d28a61918ee85a567890400446fa1118111e40661ab606b0037301c080df40c3e4a6e861e8342050282e22341c1a7405cc4318b6e583372476c2e642e1d67a02e1a11beb3ea02342d84408ec866a5869016e410dec1e20968140a08920459119f05c549a08c7786f521bd91bdc8d5b035801ac40df00d9e035d01c10187cb6d3421f286a82e2a1329132cb06b02f085d686cd81bf80e04070a04cb230f90c74894e511105aa0a4c04840273a11ba16f412020b4a0b8745c322dac83ac11a568fc886608008d3a434f234fd675e8cb7032f0198408b0066a03370198068fc1026115611da1ab48d5f46ad81ac00e04c61a1bd48dee46ad81ac40e08d09e18ee8ada02de366886b7a35d91ab60d660382b427834123419196e0cba066d033599ea4100510b621ee08028fff16420d6ec6d08885b0713a21ed1ade8d7646ad835980df00e1b0382aafa8200a3ffc6c90887f03a403a7c1d4c0759075d8205811de0e675b36ad6b467cc10fa0a283671063ba41502e142b6816dc8c77482a261d874bad9346cb885141100b66683242d98c70dc2b686cc2342746ad835acb96c2b69b2fc319c2eb438191abc06b62e5b0c77456d03a596c9e0eaa42d482e190b780648470da356c1ad60d6f2e5b34b51ae9b07a82f882ff817fe0eaa583d0e96852d23ffc6bcc0e66073501ce81cee0e7e03a083a1c6bea0e6e5b0d81cd909d2363542f882ff85e7ad7061ffe3631073d2d2d5b0f4171518ee8ada02d482e190b7810934358019211b9e0e1b46ad81bf80e0428c5461f21600183685e0159f0fff073d2d74d677c145017fe28fc16930d7f911dc0b7a1b0285c2852d228ed9f54100119b4866e465b819780cd40cbb0234211240890340c44b38409856d0a1a116dc8d5b03792d09d1abc381a18ee84805aaea12200b8485bc03242386d1ab69baa18ee8fff056d0d7b01cf4b5ab42f8b5a4847702de891bc31dd0b520bfe05c32d0990b78d69e6b5c35be02402d7400b84890f1aef04539aec41be121a88d5b061501bf80e04a3166ba42d360a9534279a2e2d07da2cccffda2e430a820e0187a18ee85bc1a7235c08200229690b888499024d024d80ee88eeb5846a13a419f692b709852ff160b710701a6a843e85bd0d6c90b522e1a1b0c86c443632356c0d600d66038101be80e20abea16f4260b421f214e5100cd6b120d2453a20e0d09a1ffe28c91a958d69873dc418c3814b2106b46d6326b2ad09a18ee8ada1acb8d099229c86f9437d235780d6006ec06eb03879ac8431dd15b4070246ad81ba41bae0e1b02b601921185405bc160f0fff07372d62060f41cda0b8885c5463ba3ffc15b4051405ff8a3f0517c2d26024021cf9090205491aaea12200a4205c2439c216f008920648583b0386d1ab60d9b037f01c080e14061e461f218381836a88805d70178418de85cc4264231780aa804ae0f140565856d015056a662d361a13a1879187c8d5b030b0309c1b3606fe03850a22018deb4e3428204ca842f810590cc48cc6465b832e819b40cd668fd045819d78cee9a7a4237d196c8cbb465b819780cd4066e14560c34808ec846a4234a111808b2bfce185405bc030f21c091ab606e906eb815b0583cc30069d8079454c22d3cc67cc3523145f341382002237d14b485c4463b23ffc144c051007ad21ed108b225cd19d78cee869be34f40204a223c094004684335233590cd88cb7065d032fc0ccc0cda06730353c198c0d06033c810e461a4187f42632562010bc0a5e02990173108ec891b44f5a16e8189c321e1554d2a2229c86f8437d2356c0d600d6f0362341396420d3980b84b4da11008a2f9a69c16f020d0627e3e52453a0a588c6a436f21ac0384c32d94fc68cb7033528ac86ad870282e122e190c6c043e485c835bd1ab6d09e20cc21ee09d2b66e0ffc0ffe07ff83fbd09dc1d020ffc0fff07c7a13b873b41ff81ffe078c42770e6b83ff03ffc1c4e84ee1cbd307a0f4130d249cfb490820022969107c083f0234a29ac61a49359098b0d3a434f234fd196e065e0330819a80cdc066018690100168fca17214d6131a11be85c447ff8d0b8692011dd4335219b151560cb7065f8331c0ccc06980346015950a94054902e622c6812cc2c6942102246821d429690b888a6b186923369196e0cee0345013150aca896627790cb6465da32dc0cbc066a03370c3488eecd1a446fc237d68e230681456011d919b48cdb5459032dc19740cee033b346a8335219b151560cb7065f833ac0cf2096b098930685581054a02a48740d67e08b1a065b8cec90cd4069948eea32e819b6c34a0b8885f205f305cc8200234e90d3c8d3f465b819780cc2066a03370198061a4c1b6170c8b6f083aa2bf91ab6d0120be40be636690dea491006f68f7d81a290d188d1a423801248196e0cbf03308c22419b40ceb0348819b00cf404c44d7e811a54486096b424602458154ca54a0b0c176d02c3087b14f3c868c4f102b04870d92d482e2a31dd187c861e4306030a8184e7caa1a74869e465b819780cd4066e186930ba82d3031684c3a863a513a870a94620480870da387d1ab606b106d301b488b1c336d0cdc8cba032f01a100d0009de13fd052809010702680105c5463ba30390dbc183830f4171118ec85ca063f31ff846fa11d967c0cfc614b494e1465b29f8d196e0492033508cf85b3890782e221a500d300d3a02e622c699d9410c014b48926044733dc82e2a31dd1ade8d7646ad835999ebc100111be885f0218101985b3811a9120e8cd6465d0671837c0386c0e0a4d0e61a411aa127c085f09a50a4f0a830654215f04490234252bc27a4169427b08b6b19e190b186ad81ac01bd40e1e08388b86863ba4304170c8b7b210505cc469d232dc1a8e2f9e149e50220d28b3ad1a5506964697232dc19740cda066b33a982e222f2c0bcc2cfe1a74869e465b819780cd4066e18690469852d2171118ecb276597b217180bb20baf02ed0176066fa04694234229b814cc30d2422482c7c19b48cdb43372337919be8cb7065d01978197e0661068f834980d2c0d56034c832ec1a3c06aa19850cd29192e0c8742dc016810c60bfce080088df452d231d90cd48cd6466ba19b1196e0cba032f032fc196c0666066d0339819d60cff068381a241a360691034c0353c0d580cc60332834180d0c069006970355c1a1c0d27033c81a9061a4047659800cc850b3833470595a11200812b34a421b0246d14b60530052720a083ff03ff81ffecc0a08008a5a463b21ff81ffc0fff05b302c7c190e8a4e064d018c00c9c091b45f52277c13d4332d4201020e8086c04c2458702b5c09d204310aed0400452d23ffc08128416442f82b9c0ae00a3f02be029bd09d010e608008a5a463b21ff80b40b30a45b302c7c190e8a4e048da20ec0ab0886f057b8194514ce053604f582fa913bc04c24280096b820021ff81ffc0fff0595a112008128556058702b5c575431d90ffc0ffe07ff816e40b740b0e056b8321d16cc2baa11be85c4463b21ff81ffc0fff1969a2c780b2405900234219a919ac8cd7465b832e80cbc0cda068d81a601a740d4f03480349c08ec85cc45e5817980b4085b902dd02c3815ae0c8743248aea8200229690b888c7643ff03ff81ffe32930234a11a151580a6e052f8299814d630d2422481120163e0591066d2336d0cdc8cde466fa32dc1974065e065f819840ce80cee068f834981a8e0d5603320333819fc0699065d81a781a3c06aa0204a1731155e0bcb05e502f380b40842045f5a1309094cb2940643a16e0161c0ad7021d22ba9133e1382182e325e080088df42e2231d90cd48cd6465b832e8196c0cc7066d01a601a740d4f0697011d90b988bcb05e7017980b40891a02dd01080190e840945b3011200a982cae080088df42e2231d964628bcb192b219a919ac8cb7065d032d819b40ce6034c034e81a9e0d2e1869011d90b9885d902ec02c9d619a0b660204a321d193e0c9e048da20ec2cf4100114b485c4463b21ff808d2846845358c34908900cda466da19b919be8cb7065d019780cc20cee034b0351c0d320cbb034f01aa8081285cc42ec817680bb00b2745b30321d193c059e45f5220fc2614100114b485c443ff0c85408d2846845358c34908900cda466da19b9196e0cba032f033b81a8e0699065d81a78167e840942f3020fc0b9885da02610bea846fa171118ec866a466b232dc19740cda034c034e81a9e0d2e023b22cfd167c85e602dd01731190e85d902ec02d98593c171118ec87fe07ff03ffc172c0c3f0310018840c440c46063f819001cbe073103b103c6c0f9407da07f501ff0171e05c8063d83fe90ff08e87432d024bc09dc058c18da01f85636cb1b763a10400446fa1160115c0476466d219b9196e065e0335032ed836c4204938c10010ffc05a9186002f9d0f348d474352232dc197e0cb6066d019b0637eb15c442701090204c31dd44e80b8645c3ac17020e0061e432a13e298d58a5a8773216a8a50cc6b41dcc8a2a05ab089d02930121028850a5a58d4a286c61801e6a62b0858602b1015780ac00fcf58c2a19a919ac866c465b832e8197e0cb6066d01a601a5c06a418c821ff8144c051002fa21ec162723dbe080088df569301fb161a00b2a4204a223808ec88ab167f0e1e25a9316f18c12c33573b410011ffc3175466da19b91974065e034c81a7019760409558202ddd634c237d61a4046a569301fb1111cab02080087fe18ae2336919b6866e465b832e80cbc0d470342032ec0be88510051303dbd0f60b12d189f84098288028981edeb1450f610400586001e690852312b4288028981ede87b0589c8c4fc628a8cdb4337232e80cbc0684065d8c4b4204c237d61a4046a4234a111808ac11da0940088f04f5211a90d0492d861a50400433523359196e0cba065b0341c1a0c312d0204a1280111e27aa115e04b10a0330d0188b03f3d61ecb0f402002296961be040945538477514cc30d2466d2336d196e0cba034101a6409e888c6167f0400452d23ff80af22d2603f62152461fe310342490c34919b6866e465d019780d32069c065d82ddd6354100111be846a444730bf8200219a90cd88cb7065f832d80d18040945550ac787e7ac3bd0cd48cb7065b0336861a4c2da08008a5a586f81025154e11dd44930c34919b48cb7066781a28158e8549044d811602344237d1976865e03370c34808d4a8ac023b222380fd8a61d45b7815488da4237d557c296a152c30cd182e07ec822402ca91a5c8cba066b0c1a011be8a5a4224011a9165484920f148696828a221888eeae958200232d819b40409446faac1008d4844608ed04004204a2a9c23ba845803352453459fc22b8467c154808b2059e42dca7e386b7a1ae10d748d7646ad835780d620d6606c30379c1bfc0dee03828120116d612dd0b850409454b308a838124880703c1ff81ffe0e2742c60e5e8200a1715126e049c0991064818ef0a5a44d5214c84d3c1548563c100111be8a5a434521a31196e0cbf065b033680cd80409423b21050a68c11144efac1a214b484e95fc9091b465b8ce6852d234e90d3c8cb7032f019a80cdc046a4249106d823521120204c17150bd805ee0c3d28c714b5040042e2233690cdc8cb7032f033b81976069e0262a6fdd7f44423d30ec100111be8a5a43ff03ff81ffe0579181d8c06919dc8cef433c232dc1974065e065b033681a360cfb034401a401a4e0409456b82c38560804764218028ec5ff68c16049f89ab852d21ff81ffc0fff042f824f8098c8cee4677a19e1196e0cba032f033681a360690069b8349c15ae0b0e14638100111be8a5a47ff011d90924046a4415011200aec8aeb460b8b6a82002237d14b485c44262a6fdc6016040944b301078560805cc4234a1a79124c4b7e11be87fe07ff03ffc196c8cbb465b819781a1e0d1f0693019b80d1c0b0e056b8ab0111be8a5a42180249808d48906044702a6c575c28980a201ea2080085c44335219b1196e0cbf065b034e80cf2a3b2215017321ffe0e7f48609f9782ae0bf6c5faa875803c281f000fa007f007f52cef851583a780ef80f7603e281f29677c100111be85c4572e215e45f66880f0204021fc0880044103ae03ae80ec004684335219b1196e0cbf069d019e40d1804c54b4406fdc0e9885cc4259017a41d3685654287015245a4c3aba080088df452d217115ea88a86054381510172e0ea603dc83e7c0fa80faa03ec010100b9205654345234591a2e868c468d232dc1974065e065f8198419b40ceb033f01a941a9e0cfb0348034380cd8067a0262a13192d100f5657c122678133e0aef5456011d9124cb7de11be8a5a43ff0bdcc5eb684300268011d909242f660234a1844122c0456048baf5c846fa296918ec8c1702688321d5ecc04764493011a9111c07ce45132d26846fa296918ec84920527011a514de8456048b0326c09c225ae11be8a5a426a22998147604694457047682002237d0b88aeb0179ea1264126c0ef703c20131919dc8cef433ca32dc19740cbf066d033ec0cd82ac0452d210c01476134a11be85c4463b2bb305e5a2f2a442f824f8098c8cef465d033ec134e84d2460381459677c31d9190c0fde59df0400446fa31d95e0e851607c3811c811ce2aec152d2bc440aca854a02a4815c815cc2ed55680032dc098a8cb6066d034e80812896620bf2f0e0262a6fdd763c33b919de8cb7065d09cf919f60c16211b040042e2231d959de8c06060383aec171c2ef757638131519dc8cb7065b033685cea10260800aed5465b832d819b404095771a19b1197e06790346013152d100565425883d790a9207b642870b4987eb4100111be8a5a5582011d908600a3b04930135108d28cfb420f032e819de1316199e066a067d01a280acc85654573015245c3e135211be85c4463b228bc0c0cb3be080088df452d2171118ec85e9041f8a9a0081285cc482c832d919768c070303032dc0cbc066a067d019b85158047642182a9282002237d0b888c7645cb018800c440c7f032001d880ff82e6b174a232dc0cd40cee034501a582d1007b045130b4980fd885490593a2d9c259828ac20330400465b033680812ae751740813152da804ae025883d391ede86160527813991b548d5b037f01c0935e419e50cf48cbf0330819b01a341afd02b2a3dbd0a920510169307ec82002237d14b4883e041f813150cf28cbf03360ac1171f42a58127c2737026321fb119dc8679465b832fc196c0cda033606bf41ede85105a4d05c4463b2b8f10b940b96063f819000ec00fcf42c30b939269aa1cb49b6068a82002237d14b4855202b321a290d188d1a465b832fc0cc20cb6066d019b00cf42ad208130476449304698200217115b622e12170d233b919de8679433d232dc19740cbf0330832d80cd00cfb0336034685c3685861473a2b39269a0499049b015245c3e09a642ba04d2852d22998146e0a3b59eb07815b87040042e221315098c96880dfb81268127cb7c2080088df452d21711150c0a8702a201ee41f3e0f9a42b2a16180d148d164346232dc19740cbf066d01a440d20066c16fb011d9086009260575a24182354237d14b484920234a245809182bea08008a5a42e2231d95b868586147ba8708180e06040302818180c82063c16e5a20fc08128cb6465da32dc0cbc0ccf0335033e80d140d36033702b390a922dd042180aaf4832c29691ffc2dc0426a228ec5b5410010acc868a465b832d80d220409441d0afb87bd83f2c1f8ea546080085c4463b217a4107e04095534032d90b988cb70603818141f968d1f02c30aee82002237d0b88880f0204011000882075c0755a11a10b0c066a4336232dc197e0d3a033c81a30098a9bf702b3217a42e64100111be85c443ff03ffc59de8856042b810b010b408eb071321c501c5e071e03908393c0e58072e4403011c459e08429167a0b4940b988d3a469da32dc1974066a0677033e80d140d1f034b01a9819fc04c64b44024ec1c768a26145f0a3f044e82d6542a4839390b4c2d26168381c950aa4159a14b48ada02b2a4a100aa207255693039395a6aad4e02e1216c815de8609060b818a8164e8b3a0234a297c5a720c3b49500702852d22de80b780480429081505148e2d36169c830ed0c3c860908a7231ac09a886f845330356c08d486d8022204fc83070185809c238ea318c1c0a170c8b8745bd016f0212684804358012180a420dae036d064910a8284f9450304f182d32c7282aa0b4700aca8d1a4330819e82d100e3b4513220282e2215241c9c85a61683815990d148d1a465b819840d280698033d02c68098a968802f4038ed16768a2605b7a61d82c3015c80e4aad000b44038ed144cb1ca14b48cef433ca32e8197e0668067d819b009a88a66051b8226c23543058127e1bf7496809a794688e2b95170abb0598a2c98454b010a010be093e02b2a131919dc8cef465b832e81a360cc60348034dc0d420416446fa171118ecacd245ad82d7c15de8c1602aa05cc856b8237d0b888c7647ff0155054fa05cc460b02ee915de890603250b6a82002237d14b48c76469d234ed0d3caa68465b832e80cbc04260335033b819f40ce70337033dc0d5204c54b6a020fc083c083a0266015950acc854902b902b9809a88a66052d828ec0a3c046915830b27008ec8c8742dd091b83ff03ffc0f0c07d153ab08df463b21ff81ffe2c6745ad016b816bc075903c301f040fa20fdf03f9239f91f8ea8d103b7210a458deb1f61bd48dee46ad81ac40df00e1b03822afa9585215240fd2ac70465b833b82d1019a207ada3da90a1c298845bd261d9636040082d301fa50a92ac2a196c06980204a11601554167a08028c7747ff8b04854b42c264d9b232d90cb88cbb465f232dc1974065e065f8347c0d32068e069582b5c5862ac4843a483bec0f048f0e078b0205c1cd68a2a05ab2be29622a1f4816acac0e08028c7747ff82d5855ee2c3d47538af987cdcaea10b88abc842c702c6856be0b8755bb216c8157605540a710aea83ff03ffc1dbc076a03b203b5c0ee20772439a21d1855c4b0760b888ace42b3215280b98a73e42f4832dc19dc131651922a5e465b232ed196e065e0677033e819ee29a514c42a4583ff03ffc56ac84290d9b22af8196c865c465da32f9196e0cba032f032fc19dc0cfa034c833dc1a562bab42c70aec855ee2bee076f01d901dae077103b921cd11db4a9a5113a02e19170e85bc27c50401463ba3ffc57b42bc8475383e6d0fa407d6020601cf1145429e64906a356c26ca0d86070d8120120a8457e08028c7747ff81d240f048f0e078b0205c1cd68a2a14f3248351ab6136506c30386c0900905455e107fe07ff8abe4560628c915d42aee40e840e864515089d0517c286b4240216f14e0c1ff8292e0ff6086082e19170e85bc215f0b5607ff83b780ed40764076b8aa4439a42c68560c2af7574907fe07ff839ed292e3f3a0ffc2b99076f01d901dae077103b921d181db6a9a51464a9888200a3ffc570c2b87475381f480818073c45150483553cc88aa09b28356c0b3c8d8605b78457c2404add9587410051ffe074907870205c1cd68a2a0906aa7991154136506ad816791b0c0b6f1578048083ff03ffc55f22b0314648adb81cf6a8f81f9d0c7747ff8ad7c170c8b8745b7816f016d6059e4240222a80d8cab5706b301d089c2c37a91bdc8d5b035881be01c3606ba03822aff8515120d82002237d0b88aabc1585215280a92057102b902b98157405cc5590a33b919de8cb7065d032d8198e0cda067b01a500d3006a206a7819a00ce20cfb06a70355c08128b1a04b30acc008ec88b60210224682cf4296918ec8a3b04d5a1351093c04cc444d03158120e8a6e064b8321d18be0c1e0bd50400446fa1711098a99a204b3017a00812a27e432e232f919740cbf033481a641a5608ba458d0123059dc1ff81ffe073e4a4b8fd782e22159525da05544e8f0b5602d30edb8a588a5a83ff03ffc1fcc94971cff07fe07ff810f80e840e8648a712d487ff8a6a8733c1ff81ffe0efb07bb83e3d1cec94970ed50fff0735a1d911454457e080085c4434523469196e0661065b034e80cf41b3651d90400446fa2969549caa9142148ab4055788d3a434f2a9a1196e065e0335033b80cdc04c5420f2abf846fa2a5810be093e0263233b919de8679465b832e8197e0cda0663019b0082c8445145604768234a12495574226ca68c100111be8a5a5556a33b90cf28cb7065f832d819b4066c0204aa2b023ba892608ed0400446fa29690b889bf70262a173112cc055402f4054f408128565465b232ed0a9205720573032dc0cbc227e467d019b819ee08ae0266011d914761352080087fe03b881dc920d205a6076da152425982a68153e8102525da0cb6465da32dc0cbc0cfa067b8a69511e417110850085f049f01595098c85540677233bd0b988cb7065d030581a360cc6034801a8417748ad7020b22c98577c10011a748d3f465b8198419dc06600d9b01025127c131a08009b360204a2aa82b3410010b8884290567215990a94273e465b833b8098a85e9041fa16882e221698548a84290567215990a940aaa02aa216882e2217150ffc077103b923b691db6906902a484538158c8ace42aa06cd90cc08661069f81731175c043e42eb235d9184e40f60ffc0fff02c30a3dd085204280d9b232d90cb88cbb465f21981196e0cba032f032fc0cc20cee067d01a280d320cf70695834fc54128b56076f01da80ee20772439a21d180ec80ed714d28a66511dc88d208028fff14f80a7490e920efb03c303c38102e0e6b43b2228a8241aa9e6445504d941ab60d8602a904a110900854908afa2c6816de167a080285c547ff815141d4e0f7703e881f480e78a9df1daf0ada06b5835bc1afc0dea043f248404354154825088549051502c68241a88aa09b28167916de44960fe48e7e4a4b876e83ff03ffc537e0e67073b039fc0e840e8653c204a110a922274039f22e1d53108b6b024528538849a453090841ff8535429ba47f32525c76f41ff8535c0f8f03b921ff825088549051503f5d2538107f0860a9868a4b81da80ee229a7533307fe075fa525c3a34122811dca14e14b48510051301da11d9e849e051b8261912bc13704266030584d34a65516ac05a609428edb82e22525c2508854a02a4817311db6a9884288028980ed08ecf425912f0913a0a2f8170e8b6b09010400446fa29690b8887fe07ff03ffc52542951079d01dd80e380f3f473721e850f44079e4497813b80cb405860bb68a39d0d14868c468d232dc197e0661066d033ac0d220d3a0336019e8448628d24d7e89e79092404694235222ac091809160204a10500988896b42f482f3c57f429690ffc0ffe07ff813a451ee072603ab01e081f3607e803f201ef81f9487e6073da3f39125e04ee032d0a47914ec2909147c289d0517c0480424401484170e8f5a42d305a211f8c8549139b92ed842f824f826d6131a14b48ffe1492213a451ee28441f9507fe07ff03ffc1e7e8e6e42c607a1948e01c7146fc29690ffc0ffe07ff813a451ee072603c103e6c0fd007e403df03f290fcc0e7b47e72a3e151f229080f6908ee4c490510113a0a3f00a828a4f0294014a40f48a8fd42d309ce47e34a30c5c3436f90dc0a2710dc325cc334528d11db5040042e2216182eda28e7434523469196e0661069d019e837ee04c5426321731127c42a2080094e8269d0c7745278150533368dbe465312c983ff03ff81ffe0f3a03bb03cfd1cdc87a143d101e790b0c176d146801d9916ac525e4f3ca1ec4346232fc0cd8a2b230c48c163121048a0477285b849311de86df0541885226bc8433887b863ba2df90c909ef50de9048046c321b110d8c8d5b0358035980e04070a037d01c40959c19b932c80cda4337232dc0cbc0cee034f22438ac50a5a8335219b1196e0cbf065b034e80cf2890e08028616027327da9108c2ada18ee8b5605c3237a91bd686f646f72356c1abc06b0035881be00e000e1b06ff0385c3248870408a7018e95110061c496921d382e2a2b688a5c100111be85860bb6815482692868a468b23469196e0cba03308336819ec067e069d033ec0cf40476512d010c008128a96112f824f836688c163f550b564c3904be4eff04f00a0b0ada27c70d5a46ad81c08214852ae08008b67044702339120e8458042f040988ee840983ff03ffc50a68ff643a1219680b1804ee2479277b4284829e80a7c0539141a2a0e05088a84853cf0145141e41ff84f08858c0515077283ff03ffc507e0e8645878e7b83ff016300b103f3a0ffc0fff039b216303ccc1ff81ffe07f242c60e7e9416a2dbc16f4282f083b279d846faa0a063b4237d18eca79713fd216b816bc0b5f031f03f1d0b0c28154513828780edc8f6a42a9011640b3c8698434ca32dc1974068a032e1fb18795aa04814541dba0ffc0fff021485db443d8868a434623469196e0cbf0330819980d220d3a0352819b00cf4224310fb810e015f4857e45530612828a0794846fa9e754fac27d8428801450144c0f1f43ca23c7908b2058602a909f8c29c20566434521a31196e0cbf066d019b044d411da11be8a5a465b232ed196e065e0335019b808ec8926022308cf828a028a83b2c1ff84f5e27b042c301548145407724288028a8144c07684767a9f0d366c8cb6465b81a282508854944c305664345234591a348cb7065d019841a740d4f0350819e8334407664838010f91ade8d5b037c05e68b6ac28a876d41ff84f3c0fce428801ed14c0a07a4421f235bd1aec8d5b06b301be01c36070508a70537830f416191bfc3ffc1cf68586028a01cd946fe9e120ffc0fff1305839f81d0ca77f53c2214400e72a6050737a18584f0a8d5b06f501c08170c86360c3d0ada4f050fff0515073483748375c0ad898961ffe05140e6d041649a78cd683ff03ffc4b282624073f03a191cf6865a05bd02c3c4ebaa76408de01cd94ed6271b0e690a5a47ff8285c14340739439c214a1350429691ffe0a1b050b01cd10e7285284b890fff056d09ccd0a7411bc44eb039bd4bd28d5b06c78371c0dd20dd702b6274682e2232d90cc08cb70330833b81a7e153d0dfb85cc87ff89c800e68a605039ca97140b049282160f040042e2232d81a74137108130549139a2112010be093e265912544c410fff138281cd14e50848e052b89c50c4fc1001366c0409454b0565856d04bc91ab60d8f06e381ba41bae056c0583a309c09208582445d8ab6856d04bc91ab606e906eb89c450ad84b1e1ab60d7e05ab046e8200a2b681b8e06e906eb81be00ad80b0748ac04b150b048c272615040147ff82b684dd2852a052b814a01cde8739530281cd94dd48d5b036601ba41bae06f802b602c1d22b012c542c12309c1c0e86b006cf0947c26541c09329410050b8a8c7747ff82b684d0ca6a0039b210a44d708d5b06b3835ac1b7c06f106f501bf80e04054145c3217090a400b6e421a01658165c26bc46138185818540e6f4324297340e1c8e1e439ca35780d6006c806af81be80baca5c50209212b041b417150c3c8c3b45dda09f8200a3ffc15b40d5a06c78371c0dd20dd7070d81c440ad826250737a97340e72a6274205031dd0c908c2a131102ad82c0c11a13c4019e64d2e054146df21b851ab606b1037c0386c0e084c1a0a40268d46ad81bf80e042652461501879187685fc413f0c77456d01ba41bae0e1b02b604b1c32443ffc4c7c07365337a356c0df00e1b08ac04b511c0c8e074382235780d6006b1036e036780dc204ca44cb21505148ca44d43ab0401456d0359c1b360db706df01bc41bd4070202a0a2e190b848b6e452321658165c26451329230a80c3c8c3b53272456109b206f944c7a3578108c06ec0b090c77432424b152688387a0c3c8c3b45f7817f0136c04d9041b0263d2064873e0c2c061e461da4561135c06f950ea209e856d010a44c6c8d5b0378837a80b84a61d16dd040142e2a3ffc15b40d5a06c78371c0dd20dd702b6098941cdea5cd039ca97400802a5c508250616160f25b512cda610831a03099069410010b8892ed4c3705a6113a0b868966054f437ee42f608028ada0209235691ab60d6b06df087b443541ff80fe40fce42c402de93024171515b4043e4994a35bd254a96f60852973615b4065912fd010f90d7086ba46af01ac40de40dee4bcd05c543ff02b680a7411bc44eb813a80f4ca5c403b9210a44b9a0f6e52f181241117e25bd056d01bc41bd40b8642e1216985b7410050b8a8ada06c7a1b210d9286ca46ad835780d6006b106b5835bc0dd406e506ed010f10ad8086a4583a1609081496da334c8cee433ca32dc197e0cb6066d019b0d7ec22fc2484171515b40b5605c324ccd1bd488bb06ad8371c0dd20dd702b601609160e8bdb156d0a5a43ff0966c1f9c858805bd019644b4a853a08de2286c142c077247b722d5808bc4cce14b487fe12cc241a4087c8a1b050b81e651edca4b523db065a02c6013b910141ff81f9c877242c411d283ff03ffc0af20586120081fc81d0c8659052d21ff84a7ea54612b3a29a80a62254208de01e6511be8a5a43ff0169816ac0fd743b9215480a920a17050d02b191edc8f5f4345234590a500cb7065d0755819b4067103d0a11d908600b6704470907846fa29690ffc05a605ab03f5d0ee4855202a482b190d14868c465b832fc196c0cda0336053851994356c1b3609964265212a8095240ca1c368e1e46ad81ac01b360d5f037d11e682a0a356c6df41ff84a8411bc1291879983ff08dfc16ac1dca0ffc246c5297a2478123e253648de28dfc44ee1dca0ffc251a43ff08dfc0ee4846e52158d7e863ba1ff8494c251e42470295c4a46079951bf81dc908dc90631afd0bfb0fc5084b50c1286da108c25ee0ffc251603b928dfc0f328bfb0fc502fed0c6c10050b8a8c7743ff02b684980249944550117811760f6e42a9093891ab60d6b06b7835f81b7c06f106f501c2810ee88de42a0a1705105c0412443522db9480e06ae4359213580b1c063846af0359818bc0bd706d581c201bee227e02eb231a917f6065203cca827826929b3610e187a68200a2b681ab40ddb020922c6c49aa08de4228820b810ee86b851c986ba8200a2b681afe86c046af01ac00db806ee037901ae40dc006f6043ba634c0a8285c145b7220b808300a46462d0b3683ff092d11ab60d8f037c092e43fbc3dba14b487fe050b01e6517f67eda14b487fe056d035f80de20dea0237223790b82845e07b722db90a1404521ebf0a5a43ff027380a7411bc427508dfc0f4c8772524b228581edc845e023721241264a35fa0b8887fe1244a356c1afc046e4455011781edc855204af0879048f24d26080285c443ff035681b1e05520248222a808bc08bb07b72104912bc082610f2087192508866042a5015240cc2227e469f818c42e64356c0d620d5a037c0367c8f3431dd0ffc242803b928dfc2378079952190916114ae0648470da38791ab606b006cd81c280df406395161063a9225a38591c2e870c46af01ac00d6206b6035c81b801b3e90ce0952094f148d05c5463ba2b680c72863a521ba356c0df00e1b1161219210d9c8d9e4319035780d6005d6437901bd818ae7f2a1ad60d6f06cd836f83e68265a16f6091e048f890b00c72a2e90c75070a46ad8363c1c367ffa44f008df42e2a31dd0ffc240a031ca18e90c4a23b346ad81be01c36064843190175918ae062c07eba3d7d0a921284434523459196e0cba066d034b808ec8b67262d070a46ad835691c7c2b681afc06f106f502379475617061ffe0ada032d08f4d139c053a08de213b813ac0e7e0737a8d1046fe073451ed889e047de8d5b47650401463ba2b681ab40e1b032426835471a0a5a47ff818e50c748c66062b81ce50e7c8a1604af0152443c84a12186e114e437c2356c1afc0dea0237224785c3410051ffe0ada11028880c465e073651a208dfc0e68a3ba48a721be11bee8d5b06b3035f80de20dea0359011b911bc891e045d88e002e0c89e0475423b346ad836d80df00e1b46d50ada06bf01bc41bd4070a046f217050c74859816dd0ada11d0a356c0de20dea0385017050c748c5716dd05c5463ba2b681ab406f8070d88e3c0c748c5705df8192131f88e064382235780d6206f206f71fca8200a2b681c2c8e17470d235780d600d66037901bd80d8405c14237223791176188016dd0400446fa296908520a1b0bb6887b10d148d16434623469196e0cba065f8198419b40cea0348019b00cf4224c08ed08df452d217151ffe05d651a401cd108520a1b0bb6887b10d148d16434623469196e0cba065f8198419b40d3a067501a400cd8067a023b289a844a28926039ca14a808d2897606339d32863ba8d1434a2192224b031de11be8a5a47ff8169816ac073e439a215480a920429050d82b190d14868c465b832fc19b4066c023b22498111c11aa080088df452d23ffc17fe22b7039a28c390b4c073e42a901524158c868a468b21a31196e0cba065f832d819b4067103360538408ec8b6704930223844d0046a4204a14c410bc241e0b8aa2ed43852385d0e188d5b035801ac41ab40d8f037c01c001c0e0d9f04cb2132920ea22f802eb2759d0bdc094f374b040142e2a2e6812ac05e10209230e912dc0421030c2295c248418e50c74a2e645bd843504584a2751b3705c5463ba8b491ab60d9b06df01bf80e040996516122f180df486b0070f0192114ae065202a0a78b4413e30ea18ee8ada037c0386c458486ce46cf235780d6006f2037b017050c908b6e452b8315ccc441715132ca2a5099505c546bf21b050d848d5b0358835980df08aae0b8a8b56113c08a511ab60d5a037c08a8d0d8286c24358835981b3e0e1a04cb213290c72863a45ef82f182eb4100515b4046e446f222ec08248451020c826590d9c8d9e46af01ac00de406f63f9505c546bf0366c1bd40706038502379132c85c1431d21660178c04f80c5d05c546bf21b091ab60d66037c038680bac8c570c75065c465f232e8197e069906959aac848f011b91afc8d5b20eb0dea437b237b91ab606b0035881be01c360e17038212b3852d2285cd7bc3ffc0b4c073e422c02238467437a923d61bda1db685a632f90c1f025801381130e893e132f05c444af821b8130e89bf42712265d183e093f0b990400446fa296944860ece4493011a508d4844502230241809040409420f220d8200229690b8896d40a9e813a043de1026087c8d6f435ca35d91ab606b006b321fa8d0a0d6f8200217110b8a934d09a5887080812976d421484a110a94054902e623b6d0bc805a60834845380bac8c57031d21c291c2e8d5b0358041d40dec2e1a08b010262102106746ad81be023e28d9e46cfa1ac00d620e07038612b3852d21711098a84c44274812990a940bb70af10fff073f21630087c8d6f435ca35d91ab606b006b301be01c360e17038292b3820022969154e0afa441d01070098a8a6b08d304c6425105cc8290054189a59eec86bf21b051ab606b106ad01be01b3e4bf61a3492544330810a00cf413161afc86c146ad81ac40df00d9f08ac026590994894f02541d6786af0dab82e2a31dd0ca40bda0c3104014209225ed3b701aba08008402049f07bb125ae131a0800925409a58409896b99a68200234e91a7e8cb7033081a280cc0040949a582a9c3f521d9620e030fa0ffc0ffe07fd01cb81d7c0f1707c703e3c1f5c07f207f303fd81fdea16710b5a23b80802865910c6a14e00a54052802fc87ed90df086f9437d2356c1abc06b006b5835bc1b360da606cd01b44131e897b44cd8102809b874de0bf21fb6437c21be50df48df646fba356c1abc06b00358835981ade0d9b036c036dc1b7c06f106f501b201b340dab038081c480da20e1e06d781ac8131e9fdd0617885b140a01006414831de0cb220de429c21668f7d85cc82c41fa783ff018043f6c87e0437c21be50df48df746ad835780d600d6606b78366c1b4c0dbb036201b440d64098f4240212b8402007a644cd87ba40f428c17060b085181f9c858820d3040142e2231d90ffc0586043ba10c808249032041b810840a588f6e4f56819300ee48c874f7d81aa10b988cba02a90307c0c620d460bd504004200a171118ee87fe07ff0827109320bff07fd01cb81d7c0f8f07d703f980ff40ff607f7a7e9d0b0a05880fc8a3f3941a80659106f214e03f6c86f8437ca1be91bec8df746ad835780d6006b106b3035bc1b3606d806f5036ec0d880daf03590263d0900a010024081e9910ee843202420243c10ce0412481901e85106e04210278814b13d5a04f9065581dc91ebe85c14f7d8251c128c05a602e62407d1fae886f02dc81524fc1c7ed90df086fa46ad81ac01ade0dbe0362015053bd2120211dc20cf3f6d0c774324241d432b4171518ee86f8437ca1be91bec8df746ad835780d6006b106b3035ac1ade0d9b036c036dc1b7c06f106f501b201b340dab038081c480da20e1e06d781ac8131e901102f607f74185e0877492c010054150886640a30401463ba74dd0814097b432422dec18cc195a192e321e15b4306e0a54139620d245620ffc0ffe104a21ca90e58072e48ac21630834c17150ffc0ffe0fd127edd0b0a1fb6437c21be50df48df646fba356c1abc06b00358835981ad60d6f06bf0366c0db00db706df01bc41bd406c806cd036ac0e0206c40368838781b5e06b204c7a4044095c05ec0a08081a50fdc858c1fcd0c7743ff07f250b10058c07fd03af81e2e0fae03fd03fd81f9ca02a1025223b83fba07a6492c010050a828a36043ba10b8409e041242109ffe852d21ff8104c08660fe31fc482402804008028a5a42e221ff80f4c88774217010c809080867048701049206407a1441b8108409e209cf0236013e40ee48f5f4f7d828dc0b9889ab42a90152819f6918b158d0aa61006012013dda0a5a43ff01e853bd2201003d32307c139e0877452d21ff8085c04320242040c809e20f6e427c83d7d146e09ab43189f998200a25b83d36104a196c10260ffc08ee0fee81e99183e08774200a31dd085c1ffc44330104908421258063ba41c42484100108028a5a43ff02b6810d487a1420502098139e097b429401505146c09ab467d233ed196e0cba065b01a441a2c040945632159910dc10614a7082dbc0ee4845e09210401456d012d812dc052a043ba13c4082485414433020b8133404e5461722dec148c89f746358316816dc17060ffc0ffe05ff8fef820027f082e241e85139e26ae19f48cfb465b832e8196c0d3a068b010250b988aa702a50ac68fd79fb283ff07ecd17fe3fda3dde171620d27dc629c2134a3dd907fe0fd3a3fd90cb448f2237a367a3a0c296a29c2159a21ac26ae0b8a906902eb217b02046263e3f1c9f910fca041a40b8a87fe02eb245600bf41f8219f49e260bd50c7742d8016c42e141ff81fec86001f7f07fe02c602c583f041ff81ffc0fef430007de82e2a31dd131c1f77460707e01186c490e154c0c1f09b08ac682e2a7df11ab606f83ddf0ada06b781bf810ee84da18351f6146ad81be01c3610110fb601ff81ffc0fee08ac0fef86c7048982e2a7da0f77c162058342958849c171518ee87fe060783fd90b181070187707fe07ff035ac1ade0d96036c036f81bd407020fa9a3fd91fdc865a02c610a48200a1ff81ffc1f23423e023e811dc1f3107f7a2fbc0c001158437ca1be91bee8d5e0358035981ad406e4070f01ac820221f344247010f910ee85890417810490ab4211e3e501506129c04a93a6f05c5463ba7ca00cb20541452b817e40bac98c90df508774200a2b68105e04d810d507fe07ff02ffc1f1e0fe607f7a7c6cf7a4227846f417150cb205f902eb21be91bec86b00358838781b5e1f0e10ef0449119f0ca70c910401441781210121c086704878150512b69f0446359f01863ba27d93dfa13c618ee94440b831efd18ef0541429486488f5408de869d234fd196e0661034501980f764357838741715090086c4435801be80bf2175a3b0e104a10ce21de080084094a70972c843389bb8f4d02b683d4e0c3a4f6e27b45129c04a9060da7b090dfc8d5b3acf099646cda1b393ac28d5b06af036180da00da702402266ca5142b683d7a04804f64a253c08640c1b4bcc0dfe8f612759d1ab60d6f06cb0256d09b421de09948d9e4eb0a1ac009b4626a080285c5456d036190d888d5b03580366c0dfc0d5f037d01329183685d644a7812e82094759d1ab60d6f06bf011b1090821de0e048e074382a356c0d600d6606c3036781aec048042652759d086421de0b8a9e9304cb21784178c0c3a4eff8e0782e2a36791b3e86b003588381c0e180c3a45df8c6f87ff078940a281e3903d722ffc3aac0f3f4200a17110b8a8c774eb9a2eb809541d3504cb215051b3686ce46cf2367d146c052106ad835780d6006b106c30363c0dac0711035b01b640df806b9070381c300900848a0e9ba20983b0605cc4553021dd085c082e020c0793818748bbf04fba13c53ca2049046530c6f848f0281c32b4117897e4296918ec8ffe0615818680f4a8bc744e78316c0fd48549056321a291a2c8cb7065d0353c19d40cfb0643a12949ab413c817fe788a0cd88cbf0d190c2b025b013291b368d5b0368036a81334271e3b4684d906ad81c0861d432dc992417a90d148cb70d4505f1028a076183b829de73c3f0cbf0cd91e1a46ad835bc1b6e0dbe3be9040142e2a31dd1ab40d8606c7877cd12ac0bc602f0810493bfa0c3a4329019503c1005414eff86e08ef80100509948421024801201121c0877435ca1ac01c2e31be1c0c87044382a35780d620d66036e01b841aec1dea0a831d3504cb215050d9c8d9e46af01ac00db806b905232243843bc11642814100518ee84a80306074d40a82852204cb2366d0d9c8d9e46cfa356c1abc06b00358835681b0c0d8f03680369c1c0e06f003860120118748c2b032901950133609ba443301049092088bb031ca31bd18ae16b23b3e9db746ad835bc1b360dbe04cb2150509b021de1abc366a0b8a86f802eb230983b5605414370274d50d60094f06cf0759c2654768c132c8d9e435801ae41c0e0c3a44db0877826c8253c18749d672611040142e2a2b683ac2099642652762d1ab606f80eb3a1759105e0c26043ba1ae11aec8d5e06b3037f80e0a6e7a08028d6f06cb0256d105e21de3aac1d734ea99d2e852d231d91a74869e465b819780ce80cfa0337033dc0d5204a5080aa321d08600c173a0d0ada0eb082659099484a90eb3a356c1ad60d6f06df015050a426812080285c546ad01be0082484ba0bad05c5456d0366d0d9c8d9e46ad835780d6006f806ff0381ce98c1480129c1d350a8304aa0316074d40a8285210290074d91ab606d604cb21b391b3c8d9f46af01ac00d6206b6036c81ae40de0070c0637a319809e209f74e9ba229808a016b215b468121b36265a0dc086b006cf099684550a0f860d81759184c30ea3a4e862c0255018e90e1886b106cf899682e2a65d533461d1c031d218e513dc063204cb21759324a366e0b8a870a4dd2a356c184c06f80bad0400452d234e90d3c8d3f465b819780cc20cfa0345033dc0cc00ac745538102510be09ab44d52273c266417110ffc05cc42fa234e9196e351e14b485c442e2a31d91ffc04be0d9083dad0a521c690e58a17c417cc05f202e62144018cc199b4c92234e90d3c8d3f431ca28d80d600cb7032f019840e148e1a4362019a819f4068a033701aa40cc00d5b06b30321d366c0d5a036b036d80d841cc04ddba14840a400b9a024023cfd091404e9060b84055086009ab426006e2835a63b7e08028a5a47ff01eb909e0050c05072141935e00421076fa104935a608de4227048087ff072a90a12050e050f8677908523b7e1ffc1c97421486cd91dbe8cb6465da1981196e065e033081a280d4006a9069f83ff834901a120d3387ae8200229690b888c7647ff05db43674969f434523459196e0cba066d033d80cfc0d3a06a7833ec190e8c660ccda6491146c0521029001ac01e7e86c402748305c0900848a080aa10c0135684d4449f824f8099885cc4204a495109600c1f0437014b827143ff80a200c660dce8716108521b36476fa32d90b500cb702a901fa90d1405490cfc217c88d4c29690b8885c5463b23ff8384e8a1b028603b7d0f5c85a802a901fa90a920ac7434523459196e0cba066d034e81a9e06680348034b80d420c8745b3070dc0bac85e402e622f98de743ff80df086fa46ad81ac01b7c06c402a0a14840a400480479fa1228182e101542180578852d231d91ffc1bc50d9d25d782eda04f20b4fa1a291a2c8cb7065d034e81a9e0668069701a84190e9c0448a721be10df286fa46ad835780d600dbe06d581b440a828520079fa266809d26d460b888ffe0df206fd00b989bf7079fa14800a8286e043580377c1c2e66a214b484e9049f84c682e2a3ff815b405e40a9e817590f4a86f846158356c1b7c06fe03810150518748520183705c442e2a3ff815b4046202d4015480fd4854905b306f380b9885e40a9e817590f4a86f846158356c33b806fe03811b9e82002237d0c14062608c722ee9165688270241044c82e223ff80be20be602f9017311a748cb7033506edc0f5c9af0076fa16a0dd44171537540c6f43852385d1ab606b0037c01b800bac8541461301480dd2c3ff818b407ea42a481548d9a42b681c2c8e1746af01ac01bfc0e07060d8c3a852d217110b8a8ffe05cd02eb817ec1b47076fa286c08521b8a03d7267790be405cc469d26bc1196e19aa14b485c447ff018b018de870a470ba356c0d600d86036601b401b540db6037001505146c05210290012011e7e899a0245013a436de05cc42f91b5182002296918ec8d3a434f234fd196e065e0330819a819f4066e067b81aa40cc010154643a249808600c170234a11a909a888aa022281331141e840944df020dc25e43ff82ebc176d0262a13192d3e84ae049f0271824a81e961ffc05a802a901fa90a921b3442f9067e10d148cb7065b06cd836660a5a47ff01eb90a18677a0800842821a512e30b89062c0637a1c291c2e8e1a46ad81ac01acc0d8606db01b800d84054142908120108bc0a0e427b046c852d2171118ec8ffe050b06a4d0be20be602f9017311a748d3b434f234f91a7e8cb7065d01978197e0661033501a280d2c0cfe034c819b819ee06a9069581980190e9afd076fa6bb10b500552359708df452d210a435ee0476422b14b0820022969124c04694235222bc088a102614b495e344930111823543ff814541ac24d652356c1ab40d86037c06b6411bc9ad3022201201113e089e03f521eb90a920b66333905c54361264411acc0bbf070d063a8200a3ff811bc846e445d810490aa40451092a91a982e2a31dd0e04070a031ca18e90ca40bbf187519300d5586848d5c417151ab486b246ad835980e140df73253046e4d28a22a81ab607060385018e50c748c5e0317216380aa40b1a167f08df452d231dd1ffc0ada05238295814ae0ca7065501e95324884e804af01ac00d880dff07038120118748481060da11d9099c665608008a5a47ff0671c1dbe99f542140109808128cb6432e232ed197c8660465b832e80cbc0cbf0330833b80d1406a0067f01a1019ee06a90340834fc145419f80d1801eb934901a674523829580f4a84e804af026192750849e060f8265c270469451ab60d6f06bf036dc1b7c070203850237908dc854142428291934aa04804c69a21dd136c650a0d8897a4035801be8c7e417150df01a0d48a70175932600632046f21214ccdc10050b888ffe05d702fd80b988aa60563215240fd48c57031d21c291c348d5b06b3035681b0c06c2046f211b9113e04510c5a048082e223ff809e409de0d0fa2eb80c580bf602e6218e9154c0e1a4563235980a9206c20a2487ea87ff06849148e0a5603d2a257813fc88aa0237235f932608d5b037c114e8cd1865d50a421a0d46ad9a0a82e2a1be02680680e15b40d6b06b7835f811bc84500435087782e2a36180df007110240245380bac99300319011b9123c195a1ffc05a8092a928487ff05d78334419a6079fa1e9514ac0c2b0515067790a40054146df21b851ab606b1037c01c10229c0c3a4306065d50b5067721ffc180c0f5d040142e2a2b680a40054146df236fd1ab60d5e06ad036a80df006b406e301759153c199702092219812ae0450106d05c547ff011880852175e0cd103cfd334a8a260290066980f4a8a560615815051b7c86e04370a356c0d6006b1037c0377c1c2e070408a7030e90c18197542eb218c818de8c5a0b59189414b50ffe0b6887ae82901975852d213a4098c84c5449f824f89b84313c595c15052efa6492086c045a0841097709cd0b2f18dd0997043789bf8bb68409863ba66211ab60dea05c32329816f61924424021ac0362417150df00711083a81759184c06320cad0c77452b832ac090093d7170d136526670dbe43712356c1acc107506f78b8682e2a28980a828dbe43702356c0d6006f80c92218c82eb4100114b484e804af0131526a8184a19dd065e197705c547ff0633d324e88ee0433814883276194d46ad81b400df0114e0c850175932a286b0070b987d836a01b801376993a0a830da606df01c080e1409bb42a0a63f114ac06fa44cda1ac0368c35690d648d5b06b301c080e140df731f9060c32730a5613370ffe05a3816881dbe87ea4a56a227c186c08de42e2a35f90d848d5b06b301be01c3405d64319063987ff06484c0c4356c37c41be81c2e114e0c73040147ff0640d1ab60d5a06c301be01c3604804c820644011bc846e445d810490b4404510fd506c0436121ac01acc0e07070d18fc8613018c8187486394703a1ac070bc63f82e2c35bc1afc0dbe038101c28c7dc1830258c637a31da31de18ee846e4c752357d0d6486b006b301b101bee0480452b821dd0a8289b608a7018e50ca430ea0b8a8c774c69812010d8886b0037d045380c72865203190496c61d4100114b485c447ff060a831a807a5427405b502a26131a137c61ea080288bb081008778917071087ff02d1c1dbe98b3319106c246b30e1a83581092863ba63143244356cc4fc10051ffc0e1b470f21c411ab606b006b3035f81abe06c602d1012010fd488de4237211441176104a11dc08670a56a6278313e8d5b06bf036581b4c070603850628829ce8c36031d218b9113e237a0802895a420c88de88310c77863ba183017ec1063313306b910ef05c546d301c2829ce8bc60c7504e804af04c5831d2418c385429690b888a370274812782d10986249b5a19e910be05740330861241a3405cc4553104a82288412825002a5820b418e918ae05a20fd505c5463ba3ff80c121862079fa183030c28927053d812011b0c86c443632356c0d600d66038501be80e20114e031ca17590c64192227ac296a18ee860c0c2721be10df286fa46ad835780d600d6f06d581b101c3c04804324214a8185604e544d7887782e2a17590c2818233081136c08130400469d234fd196e066103450198020948aa708130c7747ff02d1c1dbe978a452b05d800b8a8d8606d501c44090084e6443ba2f7c0d7286564358024780d800a2a08dd0d5b1b550cee4677a32dc19740d3a06a781a84bbe43ff8135e09b60c0b812010a5404e546d52356c1b7c180e05a38edf863ba361d0d8c8d5e06b3036ac0e2004e5452b06488295028a82a0c3ff82da20edf424b05d610b0a0589058b83f290fbc975e0b4403cfd2eda169f434523459196e0cba066d034e81a9e0cc6035085e582f3c07a54bd9a10b810cc17c4051505f851ab60dbe0381019602fc697a404db0470824045f752f4c5f5a0800840146ad03618bde431dd1b7c070202a0a5e980a541387090104004200a31dd0a7004d6032421c391c3c8d5e0358036ac1abe09c64209212b8106e04c4425004098200210050df48df74358035980d8806b202402104909140837080aa102509400a96022504168bd285d882f100c774bafa356c1c3606484615821dd1aec8d6603829781861597818bb0179a836221b190d600d66037d01c40bbe4296909d004c642501254837c0386cbbe435780d7021de10ce05c4463ba3ff82ec417880bc3a55180b98953d03d2a30ac10ee90631adf17600df117834382a35981aec21de2ec2177c08a70c3a8236215050d8086b00dc105c442e2a31d918ee86090306017590c9085e4032601731190e84a102a5031385dd41711196c8660465b819840d140d3f0567215990a940aa60b991011470da356c1ade21de19dc867a465b81984196c0d1a2d3f172b0a2fa48b020d217520838172788380171518ee8ffe0b97821f91ade86b846ad835781c360da70b9f03cfd268485c545eb018640bac8bbe29cf0400452d228dc09d2049e0b44233b919de8cb7065d032d819f60409442f85cb84d5c53c90c125b5610d421ee152c2b3a106e17100a2fa5b78b934453830f45c8d1ab6114e2e31040146b781c0810fc84320a79210490c120d5f461da1ac091b410051ab40e1b0209240440864061e49b9887e87ff0183828be84810b6f05c0c2d1016d4079fa1e9510ce087e4aa48d6f846fa29690b8885c547ff033b9196e0cc7066d019f81a7404764b7401759175c05cc44b305bac1f94861603d2a13a00a4c086b09c504360557022d8210429691ffc0614061381e951f9484e804af821b80a4c138a080286f846fba356c1acc0d6f03590453c209428a894e4453861f4296909d0492e10cc21fa08008a5a42e223ff82b481685428e01118124c046a4335233590cd88cb7065d032fc196c0cff069d033181a0c0679034605a201e7e969f0b4c25a98081288370b44855180b9885e40a9e825980f4a84c4430b024ec2b900fca4a7407de82e2212802b10085e04f5a17310bb8105a08008ffe02c281624162e0fca49e007de8200217112d2415ff0204a56202e641711106e16890b1b01731094204c444f3212c44efc59d4200c296909d2049e098d04004200a17111ffc14fe0a9d055e01e7e95e30af385865106e04020b34017312c6c86f8437d237dd1ab606b006b3035bc0d8806b2024021049124e086610f70400452d2171118ec87fe07ff03ffc094204c64262229ac14bc05320258820e8083c083f0234a19a919ac8cd74336232dc1974065e065f8336819cc0cff06a7819941a0c0690069b8349c0d181015448da277c086209e7431402ed80bb80c4e02b28321d16d40b76058705788200a17150bc8096602eb213110c18093b0b122356c1ab40d86070d810490900901104330249ca8fc10051b4c0702061da14f0202284de470f221980d600d5f0825040042e2217152bfe05cc42f20562008128cbb432f019b8202a848a0240236190d8886c646ad81ac01acc0702037d01c400bac901103060c3b852d23ff8094204c64262213a0095c07a54af781960229c061e43812356c1b0c0daa2bd306f9437d235780d600dab0362012010a54139a0b8895df02e625740aa34237d14b4869e4aac157187ff017902a7a158803d2a18581f9495af441b825980988893b0ae88551c3ef457210df086fa46ad81ac01ade06c402402249c21f410050b8a85d64826818302b7288660209235691abe8d5b035801c081c3c1011187d15b2061f214f0202284de470da356c6d341c151acc0d7610f504004204a32ed0cbc066e080aa1228090086c646b301c40a6f4100114b485c447ff01204125414fe079fa219c2a7415314a95855882ae215780aa3017312b100409465b232ed196e065e0335019b8202a849204570469852d21280111e04c64262229ac0a6404b20235219a919ac8cb7065d033fc1a0c09df13cd0a5a4677219e52a008cb7065f8223ca6a4100114b48d3a434f234fd196e065e0330819a80cdc0660080aa10250924088f08d50400446fa29690b8884020a80055182aaa05cc434f2546d0cbc049225bd05c547ff0179012cc153d02eb213110f4a860c049d8539d1b4c8d5b070d94de82c31523852d217151ffc0bae025081759098c8614027407a5852d213a00960131608008ffe02c281624162e0fca43ef2548c29b854a22a5c90114a950e1b8a95845382a3c187a0df08d5b06b7887b8a8521025154c0cb648418566852d24d2d0d1494f70d190c3b4382a35981aec21ee1a74869e465b819780cd4066e0234a22ac80ac1280094242f615b4087b46b7a356c0dd20dd702b60b0682002171129b80409465b21981196e06610345034fc9dec10012976296a14b484e9024f05399098c8cee433ca32dc197e0cda033614b2851b94e9852d23ff8085c0867079fa28dc09d2049e096884c6824f09ab82c3134b829104de852d228dc09d2049e29a10c160b99040042128213c204c454863bc44ac2e2c2969111e0a96056721a290d188cb7065f833680cd810154249046a820022969098c8cee4677a19e5196e0cba065f832d819b40cff0683019b00812901544478124813cc8466422b09df8677219e5196e0cbf065b033680cd852ce16362cda08129015445581248234c33591974341a1454107025610d5a46afa1ac91ab606b006b301c281c3c0df725670867136f14660a4f05168a32c10050884088603af052601454236e27ea31de08028c774a2f051f9088408860443823ec08fc075e03a72287c11b68d7e43602356c0d600db6070d81bd8170c9444063ba2839194c192208028c774a2d0519828ca8518028c81ec9143e054146df21b810dc28d5b035801ac41ab406c0035d021f911bc846e4417022f82094500063bc4b9428be90c109ff22e1d143e51161454510a13f414240a208503518ee8ada028904304170c8b8742d88512108f2141046dfa1b811abc06b0037901b0016dc845211bd1442486082e1d121e510e19561922237e484220fe4ffe08028c7742210221811f6047e03af023d81d348512046da35f91afe86c046ad835780d600de7070d837f80dc006f6070382e190c908cab02de015050a404b76080284f20a06a1108110c08fb023f01d78145408db46bf21b010d848d5b0358035980df00e1b070383868959c31dd0a3005190a830c774a03a14600a320a2a081305418a02211e825ca4ffa18ee8a2a083f84ffd0b604f622538120218ee88ee086082e19170e8b6b04878122027c24f761afc86c046ad81ac01c3606f60703842445c34171515b40b8746f5a35781b8c06ee02cd216650bc42a7e0de22dba20e04f7e20e00cab085210af832a061e8838021f9214810af42de118a88608b87884a0dea851b813a4093c04c64677233bd196e0cba067b033ec0998269a0b888cee4677a32dc19740d3a0348017310a9415e20b8a85ec12f50ace49a582a58204c2b390a941732087c8401456d035bd0d7086b9435d2356c1abc06b00358835680de40dcf06f701049170e8ad642a70b6e82e2232d90cc08cb70330833b81a7e0986425085cc880b069e848f048089cb012011b0c8d5b06f501c0827082e1a0b8a88bb048f02e191bd486f646f72356c0d6006b106e38386c1b9e070426ed0c774363235980e20192218ee848046c3a1b110d8c8d5e0358035980de806fa0388041340c3c92d42067056a430f24b5099ec35d91acc1c1615561732080085c44258812c885ec32dc65b433b919de8cb7065d033d819f642c2123c449a26c010260d88120210bc105a21082bfa11be84a009aa210a010bc04c4423b24b606774356c1b1e4832182e26ae209a15aa09400a960214013112654105a1974331a08128a9602140ace821302a9c2b3410010b0c0552094224b542b341ac037d41879187c860c22810c260bad095e029204e285ed8ab7863ba41c00c3c865408340379c1c3612d40b7d118f1a0f0b8646f52356c1b0c0d8f0248048086ad8dea820b21319256e331a16f4043e4248235bd1ab6363e19b411da1bd686f646f7235780d6006b106e30373c0d74070408998ad6855ba2f6c30f42258595c31dd1ffe0518028c83e581cec87914513815051b7c92200dc10ab644230381d2118132a22b04b520d60381e1b0c86c446ad81ac01b360d5f037d045608f3411400952046c46bf21b051ab606b1037c0367c22b0265a0de20dea24fd049e130d04b1022e04208200233b90cf48cb70330832d81a3412cc08130a272495045408d911a942e621a29196e34ea0cbc066e08ed05c5463ba2b6816fc865421810cb719b5067a43308d1a854b10d2863ba187918541922135692b819df042802500225c20b410981554159616ac4ada1ab60de716fd0c2a160f05e40bad05c5463ba4560187c861e4613817590bc2064844cb2386d1ab6366e089c11b2197433ee197433be1ffc0fff021f074088a7030f922a8187a21e4114e061f21879087c8d6f435ca356c0d600e1b070b91548200a2b680844043e46b7a356c0dd20dd702b6058283ff03ff811dc127d448f010f91ade86b8435d235d91ab60d5e0358835980df00e1b0379037b80e0a1011093f03fb825023fbe0a92058602a90ac686138ab688a7030f92294187a15b447120ffc0ffe093c848f47f7c49a50cb410674906a2d381ab60d8f091e126f88380495c30f449b5123e4832087c8ada035c248ec35d43ff81fdc106806c781be01c361011021f235d91acc070508a70187924ae496a0c18175a18ee8490452b864888480c7784e3061882a487ea820021a291a348cb70330832d80cf4040942130257c262c1ff81ffc12354477049001fdc0fef421f235bd241c488a15b4123d448f11cf85ab120d883810a486af01ac40de40dee05b705c2870f101183ff03ff821021011090e03fb824463fbe1acc06c6090110812023040146c321b111ab606b006bf0357c23b4237a087c8d6f435ca356c0d6006f806cf11f1883f8120121021011021f21ae50d7486b0035881b001bdc0b56046f212185c3c42b4808c4704237441d42484237d196c8cbb465b819780d2c066e0595a2d9c23b4100515b404ca44cb230f90c3c8c1b44a78136408248541425c0211812dc052c430c2247c2c14456009949049132d114c0ded0d6f435ca356c0d600d5a037c03678080285c5426522659097204b802eb22558209411142354109408b011a60cbc1a7a105c104a0802843202420104908d88d5a46ad8d7e856d023b816f4043e46b7a1ae10d748d5b06af01ac41c3606f206f704044170c90d50b85052a0a8310220d810cab16fd087e436021ac035cc1ff8237089da0277079983ff03ffc1d0c89db0e6d05c4463b219710cc08cba033081a641a7e0b3b431105cc829291a2820021711158c8ac745f3010a0084c42f60b408698434d232dc0cc2068a034282b19158e897f0a05087e46b7a1ae11ab60d5e06c303638091212020cfc8cb719dd0578456321a411974345a080285c5463ba2b681ade86b8435ca1ae91ab60d5e035801ac41af60d860368036a81bce0d9706d3837f80d800dee024022df9170e86540487812181876861e446d22eec08c28c1b440d010280842095a02730266c4dbc449c2b4437a921281202170c86f646f721ac00d6206c0035d110982e2a2fbc0bf8175a2044385e0b8a914118ef0c2b0c910648465505418219087e889c85c5865b8698835806c085df8c1b82e2a31dd1ade86b946ad81ac01c360e170515044f80bac8c260c9105c5463ba2efc18de86520c910bf620ef08d70242854186af01ae021f4422c67d421f9080285c5456d010600aa085e002ef0c3e856b215a90bc00bdb0bad10221b9f10c1170d040142e2a3ff80a8c0a8f07d3a44340f98854907cf22d38170c8dea46f5a37b91ab60d5e0358836180ddc06ba0240221f9090843a20b54056845c32439c6e7c2379090821fa1ffc07de4515015240fd485a80833a356c1b0c0ddb024022c6c113e08de46bfa1b011abc06b0037701ae4216416660df086fa46ad81ac01ade0d7e0362021f911bc848409010b6b0b3306b00ded0c77486da43450ca40a2a05ff02d5c15ac8639437421ac4386431dd17fc0b57056b2418c373432dc67d42d385b741be90d60424e084c10260b8a8ada061da1879209a8bbb037c21be91ab606b006b781bf80d88087e460da219c240440946f7430ed0c3c8bbb1837040942e6219810cc234fe0e04870546ad835981b0c0d7602402243c43f441fc24041330269431dd20c642821ab6386e15b40b6e4487887b856d0b6e84b30409846fa1f101fbe11da0b8a8c7746070303c61dc2b681ade06f1043f2243c5b74237d0ffc0f8e03f9047685b5907285b58b8783812356c6c3431dd1c3c19220c3c86540c91107021150cab0a83093f134d06b01b3d0cb70cfd1069210d08df43dd01f4423b431dd20fa420a0d228cb70d150648421f2409c70dc41a06c34154857d4171518ee8654030f230ed177605f60bad1068063ba36181c36048045bd86488382a35981aec10fa11be8fff039d039f823b41be11ab60d6f087d090f0901054a0553105f86ad8386c32442bf915b62bfe11be85c4482c811d91fbc0fe70b9905c447c381f202e6441502c1431dd0b78192211be87c903fa0476846fa3dec1f8e11da0b8a8bf705f705d682c305648200a17151ab406f8081d81049105e0956043f217591aec85ee06b301c1430f417150974043e42eb235d90bc20d6603828c3e832a0b7e8200a1715097004b90209217590d648d661bef0412421f235691ab635be0dc286b1035d043e86cf21ac00d7210fa10cc104a080088df43ff03e381f5c07f20204a11d91976865e0cdd08df47ff01f081fb611da18ee87fe07ff0401c1fdc0fef43fc83e180fdc0cae0c910c7743ff032bc0cb40ffb07c783f981fec1922

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20700 24795 == neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20700 24795 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 42 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 9 1 2 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 136, 142, 155, 193, 214, 249, 252] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b68 b71 b77 b96 b107 b124 b126
