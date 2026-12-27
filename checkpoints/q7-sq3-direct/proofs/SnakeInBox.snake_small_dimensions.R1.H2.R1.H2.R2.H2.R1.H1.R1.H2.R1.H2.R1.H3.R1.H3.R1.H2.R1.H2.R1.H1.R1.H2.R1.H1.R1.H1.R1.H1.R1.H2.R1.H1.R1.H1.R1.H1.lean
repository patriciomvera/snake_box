import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987412517)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687883271) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128106595131529)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59928820162629)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 100344237589254090412032012))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 114912724033677) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 64328209031205)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519461942)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))))) (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4260199) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794243) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7bb813d00f0207e807e7017c01f2c0e77022b178410cc20cc70537029d8295486bc46bd235ed0cd00cd3066b0341c1aa40d27033503ac8bc928780242da2cf825ca8fd3473b01d600f780fcbb46d0fff2f1d03fcc1fec0740075d01e181f3e0fea03ed23fddb8dcde3b459f5c71ac9fdb4c84bb8e784bc4c8736039c039f80e840e8a074724b901ce4dccd2e5482d6c0e5c8e7b6d94b4ec00e7885a1b9190b936f1022ebc1d7c0fb76dac0ffbaf0d97875b879718ab6a08faab8c70751075383adc0ec407644755a2d6c0b045ccd2e5496a7252fc1d601d640fcf07e597640ba9e8a1f03c004b9512ee0e762ec997189afea5c8f459f03e5c125686416eef21478147c0a3f03e303e3d199c0a2a02888289c0ed487ac47a3b77a4716e538307bda2cfc1efc863456070d8646c381c441724d7a707bf22cfc1ef6d38445b702be87bb43f4d199c0fd20495a2e4db2228a2a02888289c14fe054204f7176cd116c5db9642cadd20233806c603b423b491bbc0dea070781c301c8e59f92c80216109086c750031a0deed090c37ef02e90d814250576c5716ea1af1379147ccba46bafebb525daf2eb722be876d4df34a1205d2307a5a1eb9af4abafe90b2ba751ba401b181b660dde06f50383c0e180e472cfc9766d7a9c48585d970b9343b423b49b200d9015bdda18d00bd53e86158e0a2b05155ca182be039d8baaa8a1f03c004b9512ee058202c097561afea5c8f459f03e5cbafe87c62e918f7687e9a3338172686416eb821170b2668c2b05d302eacb25a8d87051503618716e3b9ebad80a2a07739748c76d4244cbad20fc6b2c90b934320ae448b670dbf9453f813d818560c2e05d302eacb25a851106c383da90dcc0de7aef10fae6bfa0e44adf643ffcba7cd7f52e6aa1e190b043beeba9a0780ba83040047ff8202c0e6c073803a021d08ba74d7f52e5f16111b99a1cba0eb05cd507e7974040eb0078103de04b9512ee0f9707e9039d81f2c5d0903c0170e5b8625d0547e9a3338ba345d222e91941c5a18a042c03c8227b8b254851ab2c13912b8513a752e8f2244c716f40d2ba36d62b6e81d8d5a819d92eac0d29bc990b2ba751ba401b18716e0e472b15a3b6d168c0fca6e81964b914fe054204f759f98563974151e2c8b5bb5215c63459f5c958543829fad16410011ffe057c073b173dd101e074a03a883ae90b0573760f0207bc0972a25dc0b04058103c0173b4b92ad7fb0f910b3e07cb03f4d199c0f972e7103f4825ccd034422e09c82c9b43f4825cc886e2cb134196cabc100108100ea703b101d91b8608cce059f59d187cb15fd41f2e5cce43ae01fd8b97d73021d65732e0b5c043cb6530faf6e63b5e081f9f730e25ca8fcf2e5f15b5ae5544b95ada25babb8c70fef2e538fb387ff81458b9628e7e078503e781fd48feb07f783ecdb4fe8b572d3e8fd682e601e0025ca85f2073b1716d167c0fd2b8c70b5329dddb29873f03adc1efe0fff03ae16ec87f542e4d1fa68cce05ad972590bb046914773b6ca50e4490316ea10f97b7c15c8d456383ac81ffe5c8f6bd80eba8972a3f4ae1cc39dae42c25dcb288d3bb29d8014601cf6b73a0e79075803c0971891d640f9707e783f4d0c828fff2e38a19281fec8cce05ad96ca5b8b60ee7428d0dd41b2971a46b8d65be02e2d83ffcb8d0851a0ee10fff07f536f803fc43f4d1ffe5b4c6da702d6c3b843e5ed3fc3ffc0fb48f9207db83ecc0eac0fbab8655c2e21e69714025ca8fd22e1ca2b1cb8a2dc3b07cbda7e87c7dc4487ff831bcb88e87b803e0a1f18b872c85b05addb2d87ff9710d1fec8977b8815c412e1f12e584bb92e587e9a3f489adc8b5bb8730b5b1fa75a7d2bc1240cabd803e481f6e0fb303bf039c809e85a7e459f5c2fa42d8eabae148fafabfe012e010d60a2a25b9d939822b485b83de03f4db48a0cce1c8595e20b83291f004bb97070b2608a2ab2870a1f028c15e387af4190112ee5bf90ff917039143e0a3324f721da19716384e7f730fff2c9836fd114fe1bce428893a991da48d6743340357cac568b0b05a7b66946eec86c62c9ea18a0181c099b2841051a29c3164c114fe5bf10ff9162f89f5f68760a220a2707af2bb15af4a1e9a1f2e07582dc38ff001d645bc0466703f3c1cee5bdf47f783ecd16b769fe172686416de096cb4b4f8db314615030ac0c2c0fba421616eb124003a3446c3228a81b0e0e12039109db918f48518051982b5c1ed487aa6d36a233811ac05910fdd0b3eb6975bb8073983edc1f740fb307ddb69fdb7115f221fa6dba22dd496ec10fec0fef076fa16bad3fd6eb9167d6d1eb65a0fcf2d3e36ca508783b9e1256893f074381d181cbc85ae021e5b288200a24ad240005161e9a96e20b71484400220824f8127e0e8703a3039e90b045b2844bb810b087cc57812c5f13ebc0e7c9beeaf830fd207e7da7f859f5b4883308331c14ec0a7a0a5521af10cd00d0706b396dd81d940e8f07ddb6d41167c3aab6d26a4368495b6d75093c0760076381d5916b65b294216025dc08780e926d47962f8971604d844d7b3b8c1d348e9f6d0d8e8840e9c8a5f27760e97adac039ccb6a08b3e21e695d58495a2d6cb6a0893f074381d18b652ba1cb2955b2d2d97da4e856382d7cb2956ca6b68e920005155b3e828b5b3cada116d040ee8baab42d75a4a9cec15d5abfa942211456f4d26a784817b22b5094031d286d018ac90661f965b316bfa81ef01fa68fd206675936ad3fb6ca47dd41fd81fdf69fe1ffe07c147c381f1ad44c3f48b5000f77032023ffcb5d685d002e881848184c0c27030a01d101d160761076303e2c0ff489772c0701ff9199c59370773228a8a76e53b007f32d4cc1fb6cd6e42f716be1150e05180519841090f688f534363023dc11ac0701241c02b7912368ab706772413059747eb4754a8ade456fa1b18156e0a9b0713043350b908b6702de121702c443f381ffe5a9443308331c14dc0a73053b014f0295486bc46bd235ed0cd00cd3066b0341c1a240d520693819a8b5a28736073783a98b5121f06080092e56d5903ac8b582897b04bf01cc41e2cd9370765a25dc71d2d3b7028c15fac783c25dc1f2c0e7607e9a10011254dab34231023181cb65936428c03a79133c14221cef68d615160a8703c016a9d08c00e5a03aa16a190be048d6027b0e9a87cb017c01cee57fd04f716a68b4fcca6243b22eb98753e53b0276507488200224a9087c087f039d27ec4399413d01cee0e760972a3acad46d67486a796772b512078007cb01d62d3d41d441dec0f6fb4ff092b47ff824ec1d76d5374fe00eca82c112e587e581ef2d3e417cab765693825cc5a5f47d7a28a8b4e8097702f853aa84bb9698d199c05f026b734eeca7613b3e0800892a6c250d4f5808806844685a334c0cd80690ae890fd342f915e08a7763f2a12ee0faf6d2d94efed29ce8d11b16a1af036303938200c37762d2883f4da7783b6e0be44d6e421e35318663da458a5536449aef435eeb49011df9033057e08ef810da9c64198414dc0a760a5521af11af48d7b43340334c19ac0d0706a90349c0cd40fd347e783f480be05a1a5a9e12358700c4ee3026c3687c4d7c24ad16dc4fbc45c921c451b0e0db723ae91264893604a06205a2dfc8a7ce298b4361bee04bbd9339c3a040082003683912ee1ff218b20d4f409b089af4c078e298b266b87437dd040047ff825dc9adc85a86d002146893dccb8b44cf0135908220409462f4b60a42fa100517268a96054b8205caff43b5e1726864145b702e490e22871246c3836281b6e0e060725839581b7e0e0a071b0394c0ae2465c2bc282bc915ec864c4557822d821948bb36b8aae1880b805b860a300a33074fa17c09dcccb8b0685252a819ac0d6ab22b05f07225092a4320366b9146e051c051d039ac1cdc075003a901de80f6c07c4032203dc912ee59b5450f814680a300a330769a3d5d1e8cd6a004371216d16956182b096d6a02bfc1216d1ef48b462c2c8ed383c0039d8b3288a1f07cb166741cee0a2a04bb95fb0b344075690c90be6240ca3ac85d8ad8591db70e8b076301f7112ee57ec07f335fe0145459811fb706406cb5217400c240c26030a03a2c0ec20ec603ee225dcb30057ec07f335590aff0485b47eda2d18b0b23b9a1254851a028c028cc1dcc87b447a9b559010dc54d7242db52e9199e866a43340335819dc0d1f067b848009e0cd940a9730f9602e603ebd17cc07582caf10c3ac2c95fb175fc244cb19c85182abb87ae82b90e76172241ff22c5f039dc1d6409772ca8152441db6d8ce428c0d4f47af41468b0b2590d6bf6013d9760cde846c3439dc1ffe5946466707e68972a1ef00b056506b17c4faf37dd09776c090468512305180519cee685c9a391c51a0b89218fd3add1d62d929828d3a30ac24231bc0fd0078007cb013d01eee0f9703c0d92a860b838c80e44b2feb223243aaff8086b1d6e81161115ebadb02f8010011254bca127a2935d11a0e86844685a19a019a6066c066f033cabd5c18410c2285fe71170a7682e30ac72c43163fc1cec59026c8335fb0435e59045c5b817ba9c4c2f985d8b35ba966eb8eb8fed562bb0f90581a75118e8a04b0b0b2c2c96358b1d4874103af01dc517cc4d6e45a301fc510dc57ec10d792cdd0d8c0dde06f50383c0e180e47aa370e76076da21b80eb00be626b73635dafd84b374363037781bd40e0f03860391c70a8d89227de028aaa46563526b7410b2c69c3b6d168c3f2a1cec58cc45f3135b91db68b462b630fcaa59ba1b181b160dab06ef037a81c1e070a038601c581c8e587c6c45962ec76dd4195295498140d790be62c54ae151b126840145b711d741724c49929e301c49103c8d8a0425838281ca65858463bd0b98495a2e4d0c828b0a2c49a2db88eba0b92688021c45187c062006c382ecd1b6e0e4b072b01281afda864c42e00299c8a941d62c4642e4d0c6837bb6421a1218b0bf428e1455580a0ebc077145a302f98aa361fc60af80afa259ba1b181b160dab038b0391c1cec587b05f34d6e8567161dd122638b7a073562b4585961c80fbc8b6e85810edb45a303f290802a6f263ae82db8a78c0b92624c81c49103c8d8a0425838281ca658585c3150b9aa3d040082f5030f80c4421a149e8214c5c194244ebf7410050c8290ca6853ae2d5212c0aaf031882bdd0c9884182bf822939747d5b183df41a6119ad28aab06a878107e9b60fec20c1001101c57f51ce50f962bfa8faf8563960e170884b37436301c041c672e5a0b043a34493ccb3783c081e00b02c58192c10a1ed80fa00fa607d5a1f21198e05f1027a1609872023b5a0b4c57ac6bd6a2be890643e4e1fa68cc72bfa839c809e80a2b08efd7f6a840cd6e82a403e49afea1f5a158e580c2c0296034b01ed80e5d1f072e9d1f07748663d3bf9d1f0ed68489960200fac05829d9b0cc7073b1600d0802d80217270f96afff0a96054b8e110a44c9eb40be54ef60ae55dd20be15e0e74703e4e1f24b84494b90be6059fca62a840ca628563d7ea833e33b1519b40d7e2955092b44a588eb85ad5386859f539f859356c6a2718ef286378331c0be2078005cd03ffcaf9a8bee03a083a180ebc0ebf03c403e180fa40feb03fe03fc9afac57c90ee30976022b1216d167c2f536880b5ebca4c204f4a4eb57c907ff81f991f975f2208ad4ea61f5ebb4303de013d01db68e77075957b9822f219051b4c8daa46c38363c1c960e27937f0fd2073b03e5caf62078107e7935b9af5f43ee167c04568fff10066934506cab680f1e82d33a3aa9d321258094453a797ef06340485579b85c9a18d01214579b1c5b8249da71286d854db217a9bc542e4d1b0c86c454d7a361c1b1405d2036c01c880de855e1449321405746d5e24707e9fa1454f02a7e8404df8a5dfc19011aa4bfbd1aa70c3e1747d5e1857dcbf9abbf82d1c9650907224008b47033d219a01ae4907219ac066a6a790401450da286910a6269eaed2576e2bb623338ae528544a773073607b7d761ab9503eac1d1d5d861dec0f0a2bb295ca878b43338ae52d39742a24ec8aba301ef0aeb08a1f051595d69199d5d264f5a89767abb571d2ba921510ae52572a03fc574daba495ca80ff0077444bb0f0510bdc4d6e646a4ef09daa8ea950d8d4e5e145407bcae750cf20246211e811e40409424e2262c0a440a7b450709faab8e95cb10a883fc943630362c0e02071607238d65074a685ee07e9a331eb8855ca41fa68cc7ae2d092b4320b2d8d0b600b924388a38991b0e06c606c3038a80e030efe0cc20a8e066715c580ff03c1442f753aa82f957108495b1db10940bd2f0459127787e583e580f000f770200a2e4dade28a96054b81ce01d4e0eaa03dc01f480fa80ba702eb15bd01dae8516027a15bb01f348b6e04bb8305c782ad093a29d091304bb028aeb6f428ac0f7807812b7003acab72c2d2c4512125a02002d4f0875456e308130e7604bbd3bda58aa25b88398492e1d6409777fe90edb47cb95b641dfe043ca77b3a7503c08dd429ded5b4d0b5c0b561f65076c45a98ede82d70edb83c003e581cec485b42bf14e4c976407580a06842369d2431bc0eb055704363036e80dc00dd206eb837b81be6070e0713038dc1c760e4e039501cb0abda87224723239291b0e0d8a06c9036180dac06ee06f3837ec1c1c0e160715037280de20e1306db15a7d17cc3ebe17cc3dca1cec07bc027a03ac81f5e8f7707cb135b91f9c0b93432021905ac5e86120613018508d240ee6443702d2814540fdb6b1e159751926063105bf02e39a40c85b802550299c0cc0d67805d9a10058956840a040fd6749a5c21820090c4f210f410b93460b817480c40557642b1018290b18059e427b023bc090c0a8f43da227cc238c4838050503d4da9ae508504d7a1338847c24ad1726864143262e8dd16de0b7f1d46212810bf80cab2b27217800c044ea1a4cf0c170605227b8112e0a8f44a9a239c08e8099607a9a271d136c8a5f03da35320a9ae06115cedd4ba8320b58a816dc391505c73499d16fc3a8c62fa819311956060102654ea1ab13a10b010dc29df1db738331db7064145b7030f9090c16040c82d60a0326218c416fc0b8e420031a484db44f452a48826bdac2c85b82255a207dad2c24ad1726b38b42c2024e82c368b3a6abb2158417ae090f429886608320a324c8d2426da0495b58000940d6012a48cf709c5bac0d8320a2dfc171cba37032b032a8abeeb8b704830927aa48826bd09b0899704c3157bca8c0863425b709ee1c994855873b03ac81eee0faf43de02f9809e80fce03f403e589adc8581abbf0c7f572ed57b85c9a19052186b9120ff91564c18fc863e45dd155ed0bd405e82ae503b6d169407e4461f0193116fc11524533d2068320a244cab500f5e4485157000c988c3f2adf2289c3d342df80a62454a1256864146530329c0ca80c3f05c721e9916fe384e0250356a4136c0f376753340c82954b3664a54022dc13961e4609ed2c720c82851125c5852a8a72cd0652862940cc716e843a045b83cdd0f228d865ceba14a01b0e0ca6061f81b90132d4f3e0c828c660318818d00c988f5e428892e2c2954546c69cb34194a18a5033048994e18716e8f3743c8ae4c97508852802e20ba3c17268c1705d9a8a645f5d2e2ea36410050c620b7e059ba2ce90854158a1b160db306ef01bc81bd40e0f038501c300e2c0e47027a017c2ab1c2f983ee439d8aa66842c2aa703dcc0f9007dc07db03dc80eac4d6e47ff8160490c80fae6838ae4482954b53c035e26c342d443e58a6b607e80495219013fe4886e02180334919a606760693954dcaa708a36028e028e809340ed369e383d5d0a232f7a7224430e0802892b4232012507494100512568b936a8e211901194046603a901d501d7e0ec603ab31d841d248a2a2a8f01d6970a8d1bb05d9a319a9c542d2882e2e342a857546a1f0d51320b0207bc2a2603e589adca6da0200a2e4d0c8086416a4e21848184c0614064781f711dcc8b4a07edae151a95c09f303da320e40f409ac52a739499d0c4453ca0865218f90bbc06311c04a28290c98853e04750392d0e4c8e4f440f2361c1b140d8f037c037681c740dd32843a11fa78103d4da99054d7026c226bda9748ccf4334033b81a3e0d67030821845181605fc9e4104004683a1a111a1686680669819b0199e067a069301a4019e41200278333be5c1bc29b814f454b92a5d2341d0d088d0b43340334c0cd8067a069301a4019e552be90301002199e8cd24335219a019a60cd606770347c1a4e0cf70d724f068200a1905713886342421a24380a7c0531031f22079187c062209e821931a4ce85b8044b8239e400c10010802d48c6421a2438103c881f07bb93d140812c1bd4683a19a00cf406bc0a5554698200224a90c80d46047af32e2ca8d88a37028e028e80c880f724769a2d281ef4b854678103d198088353d4683a1a110cd00cd3069301a401ade52f0446982458081284ce0a1114aa258f8d4f51a148cd606b5018450c2087de476da17f82400e22e1eee4f452a2a03c690f5cb8ba4a5521af10cd00d0706b38e78c4d7d2e2c295454501c5707918685233581ad43bbc0f230b9e07db21dc5a5bccd6e451502d281ace8d6a43f6219a019ac385446678342809b089af6a1b83d99a86038ae0f2904016421a24389f60081e479f2207c8e2410011ecccf02026708b447a9410011226540d45cf03e181f6cd2de69c314f1c1ace8d6a47b3219a019ac051106678342809b089af5c5701330099c1bee03ca2e2dc1e7c840959b3140e013163d4a1f2c04015c5b8249d0928b495047782428090808ce02c2020798ea00470020c0b9500b0207bc26b7341c55322d3cc43310331814dc0a7306dba36ed1b0e0d8f06d301ba80df00dd329e714f9113dc0528102c22a3d5ae222ea1254864069efa28e86df43d5e0c808c92435e21af9a182cb8b0334019b0139c07a2478d21eb91a24068804c382ffd36fc27b8273419010c24c84a0c82b04d0c990b93461f8293a77fc242a421c24ad1c96872846c3836480e2206de27a705f2051593b1e6b743339d73425dc435ee8d2754a86c67f9321af285e2e8d00d8c0701038b0d631f874ddd90d8c0d8b038081c587468de1a9de135ba0be342f6965d4e5e0840deea0800d39b12554a761dde2eeac115ebaee08b10c7e463fae1ac70c463a209388892425602099bdd4ff25e0ac1ef01f96106aa0e3067a433e219a019b40d6706bf02f79dde52e9196bf2f3e17a62cee609a2ee71c0b386b8585839d80f794e0608e4062259350fcf2935935f0a5dc8be629b194dcd143e537703c0527385cf81d781ff4d2749add390169b401fa0a4e6840044bd025ec097c077a078b228ae270c2e7c0ebc0ffa66b72331e93ac31bc0a3437cd5cb50e8b8a6b48b9f03af09f6e96f41001a634897a04bd812f80ef40f130403810d80b020efe5cf021598a65c53474513814441dded2d11de544e11cf0acd9872c80d07434223429a55406680669833580928869e035e033781a7e06ac06b50233808e414aa0777acdf90c22852251750fff05930c134a12c8b4f436c236c91b668d5246a9a361c1b1406c60334033581b6e0e53035e035a829554ba69adc87e803ac024a91726864047ff8305c3fe4886a0667a19a90cd00cd6033a0347c1aa40d6e06bd82d3d164c52872840a331814e614aa451d0126011b452f007a3211c8516a8622024a2dea10db4d2dc45dd8363c17a4071a17d7379b030e328583c0149ed18de051a296eb7cd830821845181605fc1d4602e396f72d20645b7818c469cc86ca7910190217cd4b560db08db646c3836481c540e4b07253869a6b723f380fd00f77a5950472145aa18c820568494690181b19d1bd4b200eb14ac21ffe0b26182694259169e8db246d9a35491aa68d8a0363019a019ac0e53035e035a829543bbc08490184521868f3743c8a6fb9c91d4a2114ec14aa435e219a01a0f3dc2125686d846d9236cd1b6c8d8706c501b181b240db70707038a81c960e5606cf0392809408b0a1a730cdb5a522847128461126c429f3efe1726864168dd8cda41766ba454326218c00b885b86a0e28a2702888d278745286c607af21e9908e428b5424a218c8a406e8dea4e6875e07fd2331c0be24d6e4515d0718663d071832022f98a1f6cd6e464781d840ffc8a2ba1f9524a6930a401971d6393a0c8086120320218501ea6b8b21e5752540320ae2dd1b0c8d8b50d7a361c0d8c08b706df036e81c9c50f60c990b7e1c5ba1b111b16a1af46c501b1808b40dc60848d206a91e23c3c1e260f076921a33380a3548c21e2c8cc702f88168885da0efe68c35188a91ba2a280a34520b291a51cea91914825a46207fe688151f4a905a3338a31038b7421d010e01b0c86c446c5a36390d908d8706c501b181b1e0d92036c037dc1c240711071901c881b8c0dce06ed01bd01c740720072b836e81ba40e4e1bbb2377c0e100e2e022d01170161547361ff4d101a3e9520746675171a8c451f38495a36e81c4d43de0c8286d846d9236cd1b0e0d8a0363038381c960e131bbb22c280c9885c4061f059082f8cd6e9c5ba10e808700d8643622362d1b1c86c846c3836280d8c0d8f06c901b601bee0e120388838c80e440dc606e7037680de80e3a03900395c1b740dd207270ddd91bbe070807170116808b80b0a28e682f9a87dc24ad1726864168dc21240a3760bb342ad0b975a3143937058fae1885c8c864c42e2031f90962454a17268620188f05918495a2e4d182e4761446f81281a34a0b8e5d22aea41096827a102e0030f8136c0c16172e82c791777468616de05c41610a14f84b5424ad182e043a021c02fac0ab40c7e463fa31b90c4409f228c511d8511be058e025022e391724853025c6a259c08b809df134f092b424850ed82b902dba8b141001a2ee517144bd025ec0ef40ef6078783c4c1e0e8f1666be217c40b44042c73bd0fa607cda3ead0be205a20515b48fa8b781ef26be410b0a2c88a3603a883e181f160f7e47c7a17c40b443cf18fff11df2881cd6ea8a1217b8a2bc8be6a24f04014495b45610880044205f3513f87e7810051726d14c454b02a5c0f700f9e28a702f987c942bfc2c1215b217cc514528a323ecd76aa05f20ff1513b1f5f077e65af010f1d52439d81f960e77a2790e73455382bfc884c1ef2898c2bfc1724871147132361c0d8c0d86071501c046ea0e98e08028b93688c9447ca24e5120454b02a5c1f24843c97f10b934320a30a80c2c0fba5d3d22bfe848c1e0688ac2e4d0c828bf305fb03edd15ff0efa158e0fcf03c003e5a886c160490b2d0ff036310b011b660a8725dc849487e903e5c0f024d6e688314408a20343ee0a340581287fb7cd9a540fd39a5107fe9a500ffa9d4290ca82c08e2dd5cb42e4a198f41be08ac485b6863210b287744fe85c7424ad0c828c9305b78e8dd16fe04a04529471193e0d0eb824104fe858fc3ddc1f9e0758246a03f4d0b4405a403c083b6d716e8d8b43631436514644859137901e99a0c927b20c8287e447e52ddd90af8045c022d0430da18a506503c8a3cdd51bc8c93029408695202a383d683207a683c0d0c4a5d9509593e083f3c91a942060d78cb8b03340604c797c169a40cc36e81c4c0e4e82c50b934320a305c1c1e070c07198391c18fc8bba05f5a2ea817a60b3b42cf2161116fc0c3e058b93e3a851a18f916fe28d11c8f092b431f21c891c8e8d870363036dc1c960e26025030589172485b81fb52927692b1ff271750b4b963d06c607198beaa1d58e139d73011581f5ed04590b704014495a36181b6ede22282890d217268c1798a7052202340123174ec13fa0eb141c6179405e404d7a15a11a0e86844685215380cd00cd3066b01af00d340d6a1c7d8611a7df03ddc0fd00faf47e750698667135f49af8c3b29fa4504b46379418c76dce1b675350112826541510b023a751e0aa1b181b665059216033ef016dcc3b20a840a871ea7012519772c3b24de450331c80a28c80fbcb9120ff901e99709cf156a068857c281da1508150e0edb65d503f4d6f9a26f25e0aa1b180fc88db3059f8f5387e543b6d93de47f672030a4b1c0badf480c62e012a05c981e484f87fc813dc3d390f235024484f87fc81db6b86d275303f4d0fbc851a6f1750221dbd0fd368108edb859f876e828d0e40566cc378b23fb2430d72240f374ff913ebc0f22cff1648694038a0108e4e439421b181b24e7661b66cbda036301e999044b84e4edf04014493a125108e4047103d32e1380c208c0b241121b181b16394853b4820791b6e86dc46c3836280e220dda070f8cdd907fc10050c82cfc843f221b18167e0d8b06d5836cc1c1e070c072383f29124e849442c20c13457bc299163a8023b90f4c8db74326210680830384e06c3814a00c2286ea70b90a8a066713f2c701e87744593135f1874416900fc8cd7c1db7092b46dd037481bb60df30387038981c7633710941089b117507e8220a4fb68320a91888bde42c042e422dc8a3353ecc1f5e85a61fa70c6f066703dde7d6c297e41a42ffc70fa18469ef0857c07e703ebd168c0aca27d209bc974eb1a9e91b84f964c0a92008200b210d090c090e040f222588c428a7f02a10868509f47f12133609af4683a34290cd00cd60607034381a2c0d5f035c01af00d30060e45e7b3e0818be8a5b10762483053dc190109980a56053db3de41924a18346078483030741490fccc3ebd16944f7249002e0ed9e8619ea1f9c4f66026c226bd08008bca05e70267c509a27eb02b421058204c341d0d088d0a4685a1a190cd00cd3066b019b019b40696035e01a680d300d6a0679034ec0c228610484913d040800864042e5017900c0c388b5c7da15a10ca0082b053da42bc52f4333d509a866805e513f28200224a90c80b82425c58e0fd6a7a868446852342d0d0c8cd3066b019b019b40cfa034d01a601ad40cf2069d818450b9405e41c45ae3ed0ad08650064f820ac082810af287b48390f690400449533bd90d8c0dde03790391c70a8cef7278101ed113e60f53426713bf408128cd243352334c19ac0d27067b848009e0c891602342ec78246213f911e4052220cf0b9343110292c219485de7013098604c583d4d0c44abfe099c047a515f0a5f71390dba072701ca80e583a8c1c7f380b856393b1c225605829dd50a4b088d3b7fa76b22a1c1fa6bae69dc338061a9e01e8909b0ce8d135f294f43630362c0e0207161ac60de181db687e45f87016847e543f4d75cc3a9f1d52a1b186eec0edb47e5216843f252cdd0d8c3aa51fa70eb642d08eb383633aa58637813d276252f9432043f380fd007582751a2a280a8c10064725a39391b0e06c6036c0362c9d5e857c07bb91cec98ae3f9343ef3387476dd3ab00b04473b0fbd058207bb9315c7f268edb646e0184520a605fe61614e5702c14e9b8495a2dbc0c480b8e4505a2dfc96ed3a31168e0b4b07bb81f911f94b77661d1886bc0d8c07de46d9837f80e03388662c010029cf0b77661d181b181b160db306ff01c040fbc8f7726bf03b6d9c48ce2d644c32e74150e054103d3338d6502536e49ce08d8b50d781b186a62a94f4543cd7083ef339811bfe870143812361c0d8c0d8f06db8a53d0db40a8707bb81f911db6a9df7fe10f7703f223b6d7f803ff066dda28c893d8bf460f4d057c26e0215c89bfe8b0b1bbb21b181b160db306ff01c041eee4e212711138b59c488fca476db2e74913087a64543815049c6a4a044667a334919ae86680669819b01ae40d27068f4e2c8683a34290cd00cd60687034580d780d6a93e54dbe1e6f4e244266029580c5821c746392284913ee27be1db6c9ec91310b471f950b2626df03cdd9c1cc8dc27099235919a4866a4669833581a2e0d0f06bdc9f28683a19a01a1c0d16035e49f287ff83b6d169ccdbb65ce835490d548a8702a0927b10f4c866803360333c1a17281212568f7726fa237fd0e028d870363036dc1c4c05c85d4c4d71a6f9286be6b8d35c89ae287e4476db36ed150e05410519127b10f4ca46226e6219a0199e06bc0360937690d088d0b4669819b01afe06aa06bb4dcb83202190594080f375184017210b780b7e0326232681924862a02960181865bc35c9fa3419011ffe4d71459302d391db6cdbb4519127b10f4cc9f1671d4dbc61d187de827b0e36a51dd36e43ef410057e5e24ae08028b935e0aaf05174ea37480363036581b560701070781c3093d6858402a102a1c09ec48951a98b36581766a05b45e902f4c15540b3b440f2242c109e476c05c922dc816e60aef088c08bb8200a2e4d0c828bba02ee02eec0bbc0ada455f82079112c3a78420e22dc816e61118023b222ed7012949c45bf922ad0b908c6b27c50f7772250a8a70190a8a08032392d1c9c872846c381b181b24e76a5274cb7709b10b4b0fc930d00fc90d8b5cb64baaa531219840a800a8a02a304019199c0cca0725a39390e508d870363036481b4c06d806ff838c81b1606de265d215f099f889ea02bf02bec9a6c4a7103ac03f4d1f9c0781051581fa09a948f7796c90f771144849689a7e4d4355d50e986684c1db1097013e52090cb6ca67f2244c609a2baa1ca40e9849714c8111f2c07a6821612e580f0204004495334a108c20462049b01d780ec2076465cc932643a45347c0ffc0ffa07c7130d9122604b813d69205e584d345c14564d0a43ee2bd956ea00ee6425c4b288a03a3ed91ace8d6a5ba8019a019ac077145158333c0cf00d0a025c3a1ea6838faf87adb2e387a5424a90c80b7500515933f9146e051c0769a12e259f43b6d09712dce99f4c85b972d0758027a024ad99cc8ef703c401e281e2ec85b03bf30ec41ddccc65045fa22f914564c634a1ca249d12969c6a99a6842c266e9337c90b63a34266d8fbba42d8e8d03ee5216c74683eda90b63a341c5b83dc80ed88a2b092d08a2666541fa02256bfd207bb83b6d0a2c4ccb640b9407828b4cbca661a48010cf486680683835c8972e26be96503a1e431d231d91a0e8668035e480587bb88b3dfc9c190199348612061303238191e076103c501f50172e0c8603ff218e11ae486680667819e8993a485b242a01f7174684c5702c1090281dcc87a049000279a594427a8281a1fc7970f0758993104b896730640663fa2fbc0bf0064803c401f481ff48c1b46b3a35a90cd00cd60667819e80cf00d0a022b1216c1f6cba34262b81dc50a2c04f47ffd04f4262903ddc98f2c85b1c224b96a63123c5d90b6077e42c110ec41ddc909f084e082e098ca0a2b1cee08a247ffc3d34208901d991e0ca6f40ef1043c051588b3c3b35316d7468481907ddae2dc0ed8a7ad96d14c5644899216c98288582808f0edb47e9a145a5b4417a0304d30f91dee0f6e07c7331241da684b8028b12daa5a2531080928b04d1d308e520976c08ce6707042c1ba803dc914572ef298384bf2261a23e5c98424c2f25fe0f3c40ee8b7501f770f972610930c1158f305a9828b8f525af8e45c281a4bce65df219a00d38a7eb435e033581ad4061154418fd3825c028a879e23d3d240bcb0a821612eac980c086b26049305178664b617a21077e03b623eed609a2baa1d308e5201eb68f4a43ec2144201fc423550a8a8a61fa7040145c9a2a58152e07ca43eb32fe01f24908d5453285483bf2efe879e23c5e97572fca15fef02e08008ccf066f819e89630102672244be8453d052a90d788d7e4334033680ce2067c7451064065ae250350cf4867c5bdf019a019b40d6706bf273084cf0142114248c5e11fd092b436c236c91b668d8706c501b181b6e0e1b06f9920bc250414ea5e6419c41a6d2efa71ea4bbe469b234dd1a76a7eb43340334c19b406820343017281794a8fe0bc818420ad4cb7a15a74b5f22a492d0431d42db86fb4a1c817250a26028a03d5d20563d1a199e866a542ca19a019ac0d6706bdbbaf9c891fc78495a361940a692f646c3812c9824c10d87942140d1c682eb7475b63ae529550a32244c0125180fc249e1d4e37501d5705e60c75040145c9a305c152c0a9705d38175887643e4a9022f962090405300a1940430d7933ab07afb04243d8435c91ae686ba43340334c19ac0ccf033d01ac80ce40d6a1d140eada5ba4100108b0cb20115f0400422c2f370457c1800308d205c879a4b09654704968451213e51a9632b0048fc34b97a652d3e24b4213511448e931fff44968fe3cea596e90d6325ad03ebe688010025036333e0efc8aff1dff06405c8912d450cd0067106b38e8a10c22867c5bdf017f890ac19e80d7929e61a5c86984699219a019ac066c0667819e019cc091e659e891f8495219010a387f32178e05e61a6b86109f110a7b820021161115e8826269305161144891b86f983898219a85c84495a190574629129465fa13683630391c18fe8c7e4310830fcb2bc35c91aec8d774334019b019b40ccf0685bd3e820a3929a021867a86638ff01e9a4297c143c8a8f48780de7849521271110e7e2a1254891f448f2234808f0049c433d219a01ae4063a45e391fda5474af0857d92a3895e0981221d42247995f811c4466b019c88804040065514a638200224a9105408260467813613f40049c4685212b019ac0672115d0400449521901959e8cee4677a19e119e486680669833580cd80ccf066f81ac80ce40698068581361135ecad042010209c280804c4045722f28114c860e4257018010ca029ee6b4a10020800891f448f32b01199e866a4334033580d020d07067b81361956a882a20ef39e982002e8791a0e8d0a4334033580cf40672255ab2a8808d5298e0800892a448fa2479953a866806678fff90d088d0a46698335819d4067225510127111b684ac041308ae8200224a9094408cf09a488ae8200224a90ce2067406838fff909b089af4669220a8108c0cd3046da19c0092c7e6e0800892a6536129fc123e891e42340234c839804094847a333d0958095a03341f928677233c90cd0066c06678342d8a6c19017450b8f72e1d0d67435b219a019b40ce7756d040145c9a2a58152e0ada1f250987026c28a013f400d074469819a0838a0ccf728541cc08130456242d81e040eb007e807cbca448495a10f015b4948946ffa1c010e0287024543827b81b0e0d8a03630363c1b6e0e4b06cf01b501c4c10cd436d017210928894e2965497d450f82a1c0a820faf42c1126f01f9c0f77945d04014320a9b6087880b9242e42207916de055609fc2193140b60b7e158d49e8027a128a508783b6e1a14d4f6529ea46203630362c1b560db324f629c9d24b44811076da28c80f4c892b4320b27e01f94ca04079ba9b60172485c845bf02dfc0c988c9a02dd02dbc43c821fd025021f911b6e8d8706d309c98813e1e460800840144e701330438e898b04c3810250f22883a101da82c440f490751ae486680693035381ab703be91a44f460bfc0a4657fb051a1fa70ed2428c07749e2d0edb8200b188590d50b02122604f424e88a53d0d8c0d8b038081c5893ae0fd35141249686a7849c3420032038131706fa0a30358c1bc30fc381f94b73a0fc9042c1d1a2362d435e06c61bbb127141f94c15924e3214607e9cdce87afc4968938238a46408b806a088890747e542e490b908b6f28cd0cc70537014f014f40fce24d123e390a3405180769a3d5d9358842c1d1a2d688435e1efa529e86c606c581c040e2c358c1bc30fc381ef4b6df0f7d14aa435e235e91af686be43340334c19ac066c06770341c1a940d170693819a81a8e068821e69262d0858043c04d7ae7dc26c4a53d0d8c0d8b06cb01c584e4048e94517828c81ed68f565a9eae85c133c135a90c804f42481325dd1f5e85826c09494743310331814dc0a7a07bb819011f9c0c92435e235e91af6866806698335819dc0d07068b819a892c20f37427b490e87d7a10010b0439ee4fd68dd29745e09ee03630367c0da80dba071303938782a10cd42e430f85103e040964a58e888c07c1001107c0846048f467483203243909ec09ee249f219201f6c9407640bc862a48f215f01eee0f3747d7a7eb4753e374a643121b18782a07de47e521e4517fe48dc246f1115d0c1cb53c46078333d0cd49aef43340335814d40a5a04e78344819ee0d7b3d2d092a4320324550a380a3b024d03dc90f30bdfa90c50f3747d7a1608753e486247e525f9a22bce7b87d7c24ad524e3495436c2361c1b6e06e20250214c811540b7f900d0faf42c11237d0858043c1d1a2362d435e06c61bbb123bd0c808bef02fc019201ff487ec43b8a331e0be43ddc91d248e7476da8b3c88ae1fd2198e43cd0ee90edb479ba3f290fc884f61b9d244a514be84f61eef23560d42c8da0d450d6746b5219a019ac0ccf06850d4f0c07d234d198e3f4e91983f4e0c808bff02ff026c81924899b41d90fce092d122380800840145c9b226c91143dfb0767a3cd96a7837481d3a8f051877a3c1543ce21b1887540d960380810251074081e45550225840b60bb342ef11508083888ce874d0b9342e422ce9166e8711438922438090c0bd3056b0361c1b14143705d9a38181c1446c6122638ee644a87de9bbb21b181b16dec674ea43bd1e0aa1b181b560db30380c046a43f3222c7bf63cde911222cf1db709131c77227b80f228bff091b21860186407e443d332195bbb431d91ae486ba46bb235dd0cd00cd60336033680cf40d6a0685833cc7ffc486b427b027b81e6e9ed20f233a3e1db70b7305778225823423d3715b5047272a30a2a0515c86082c10e8bc76dc3f4d25cc0edb5d178faf97218b2a856381fa240cc1605e0ac4671782a88965d7709b609c9100646670392d1c9c872843ff2361c0d8c0d92028b014500db00d8b036f03b991ea6c7a174c30b93431a0deed0c7c8c7e45e98ba35167689f243110584852b4830829b0480114269e7919ed063423a937bb82c08226a310c1330ebbc292c68f68a8f59b68b07858628530053392025700a06d85a952361c71fc24ad0da80dba06f98e075094088aa02990d1f045d43f3a4095202826c4359d1ad48668066b0333e1e851ffc972c342d0cd80d7643ab0d0b50eea19b01864815e73de26be1256892759b343b38483096a83202342919ac0d6a437109534c340e4b84bb91fe50af80581073b0e7603ef51fac1cec44150fbd092b448982d7866cc27d64a1ca41096a4a86c602588362da74c10051256857223b22287c8f8a881b020701190119408cb049d812780ec00ec70320a28ac14540511076523a491d3e8cce05af024990db08db346db2361c0d8c0d9206f38392c219a8e4a174682dc82a96a6da0f780fcf05c9a19058f6a85d805d9019280e8c47b6466711ee014543b9e16bc46904edd0a2b1ffd479d42a3033381994066623d7228ac3eb410051256864163cf019311c9c86c606c591e8d0880044187cd479f53d6ae2dd14563c5e0f031cee14561fe21256864163c4a16c00b620e7f078583e78171e871146c3836188f1e0a2a1dbf38b70513828ac0a2207f845af141e936d2244c144e0a2b0288839dc1f2e0b9363b911de90ba80bae03bc23c5d28ca3bce4e163c155bc5a1b180a84119c444b041007af410e0087407810200a20794e16e9d6125687114713a361c1b1e0db706d510d30250439d81cee0eb28ec1051a124d04f407e583dde3a54100508980b7305c92389d891c8d8f0417836a8103c884a08bd063e4268b89085c9a2df80c620b37463f22f4d46851c010cc20a86054501518199c0cca033311cc9085807bc03c091cf11f2f1cee1f9f1cce12568e4b439424fc51b0e0d9206d301b7a15bc3f4880341d601f2e472803de03f480c828fcf07e9a1e048e1619322256864143de11c4c1f9e0edb47e9117a10c98c455609590c6d16dc0e4b446703f29112c0d8705a9036f812a6435e8e200781716f08df12a7064146c5a1b181c9c0fd24f350e4b439424fc57f268d8706c904f941b4c06d8036f0e54076dd1aed085846bc2370a1d440ef807b80437010c03fe4876a4667a33490cd486680669833581a0e0d6703380345c1af614aa092d03e3d0a3445cf427b027b81e64c4f00f1d0f9707e781d600f020fd21d3a8f0550d8c0db30437021a808601ff24669219a919a60cd60358035ec2954125a07e9b1a9d1db692f8428d02b2c6f1685421ea7046711f9488960820030381ebc899b89ff44e58a0f461f03ac11a25122607bc138583e5c0f020fd347e783f480a343a751e0ab1a40716e06c62353a36ac1b671a961e6e84f67f250fd3428d0dde0092887e45bc5a150813dc3d4e08ce21e451f948896022611a14208008ee47af213e8e764e2dd4efc9db87ff41c891c8e8d870363036181c4c38b7763f07bc07cb919fd89ca3b6e0aa204c4026c21a1919b40d3b85394673453d052a90d788d7b43340335819dc0d0703350e87876dc52a0cf151969150e04f603c083b6d88b40fd347e783f481e6e98120c0a90ea1240008ce2107824790fc8c40205b70e2d50c44393b0f4d109608d310ca8200a24ad0f020fcf076da3f4888b43a75231482079107444134667a33490cd49b8043340334c19ac0d070699834d80cec0cf704d7a13612400420f03f222db885808b92442501c451c4e8d8706c7836dc1b54045e422602268094087914255026781314048042ae12768200a22588c42882f231122db8891c2e4a845a1f92117e93f585810c6f0663849688ba207bc230c03e5e30bd13962ac41e048be684f604f701d608bd08b6e05c921c450e248d8706c5036181c140e13071b117501db684004200a2e4d88b413e5222aa10251e7e08ce041d02079112c05580975a2bdd177c469a11d405580b2545ea22f782e4916dd17a60e228e2746c38363c1b55127e8bcc0758076db055c3f242db81724871143892361c1b140d86070981d600802c5d407e783b6d8256441347e5220e88932207a1dcea79944674455848981ef22e3ce5198b9686f84818b8b79ca321be11be6b9580df50fcf22d322d6816dc0b924388a1c491c4c8d8706c501b181b0c0db707050384c1c6c0db322d801e04716e3948454383f4a1604100517268a9602a602a68174e0af24579a2c791134469a8b22455a22d083f290eb1156e755286c606c581d601f2e4549063b21f910c3407811c5b83f480f4cc2c0451902dcda7cc1508150e04f604f7115ad16ac3aa943630362c1b660dcb037901d608a920c76461783e5c8af6861a078301fb8716ef53a08028b9362baa25fc09840a070ef10b934320ae2dc7a9c8494461702e980f54847002650a078200224a98acc84620463c4f6a2a4818e918ecc561062b07ea8320290700c300f3a4793252a09ea5152520e515601ced0bba0ae4455513858edb892d0e4598a7e040044953153508c408c789f14549120e03b6d16ac3f2a08008d7662a1019b008128d0b069d42f786bb219b01a1706f60800892a432023ffc101608060202024bc1266072e45ad02d580e788e7b59d4890711ae48d73435d235d90cd00cd3066b019b019d60d1a06a701a401a9606ac035901a000d300d0b069d025c809b089af42e50157018ac0bca04cf02b490c1ca28e023f0dd9d165e858605870500d81040642065b0e9bc53dc39d88a088b5e1db744eb227f2331c0ec8289429550c5e179f44f14200224a908c408c703b221d2116ac0eb6520e235c90cd00d4e6ecf27d91fa70c0e04cd8183924e084dc438f0ed347c722d58198e07be514ea41c848983dde271423dc28441e0226fc13d842b81dda1f9c0e760320312b50ba0061206130309c0ec207dc626001ff90b5805aa07eda3f9910dc040060c111314081288f6055d02cb91a9cc40f1a9f046a02a881629706c92ce1a95040044952331c5eca925206b9235dd25b08668066d0333c0cf40cf309000247972580fe645a9104f87edd114888e23ebe0802892b4320a36181b6e06e207259126c103c84a043262242c848422f9117e88960226010054dec24ae0802892b444b020bc105c4477224702e3d16fe0b7e224604a08388a4ad43894190589008d8707030392c0ae2064c4579a29481c16895346c786e18320a36f80e08423f44a9a381d14a40d8f0727864c86dba36ed1b0e0d8f03820381c8d95119510be043403ac03e58080084094335233581af614aa092d0fd383ac03e5888b4445f07e9b055e22b4331c82e2440107ef22d483fa410010804081f873b43e388150cc7827512d8031d22f1c96641001125486404637816b00b544433423081188118e092e049903aad1d668eb64bed8de556f328cee4677a2be80cd00cd306a70356c1a96376c42b202c492520864e0b150400620b22a481526054a03e621f211f36c41f44b5848010cf48cf643340334c1a6c0d4f035702b49122eddb210dc092a4569234d91a7486680336019e819e4e8ce8829104215f4e76210dc3ebe08008409440fc2ffa1f543f583340334c19dc0cf67fe7415c080311c44c090335819ee1200048f2247d72589814199f0a7a0a5521af11af68d7e43340335819b40cee0335046dd0cf904f287e6c1710fc90faf43f23083d12d6096e0847b07303700423d1f95040042010207c873a3ebe0a8c10065ca3845ea175225b8c0c4100512568b934fd687e206eec14b2440f212a011768852056d22b7987808bbb07152571455b419e80cf00d0a7ffd0a7a0a5521af11af68668066b033b81a0e066a743d26d8022a02e4972d622fa16b6dc226b18e94e87588bd616dc0b924388a38991b0e06c606c3038a80e023a3474c704b109410bea0ad9040145c9a305c0e4ca51871b50e0a48448b92823504b621d346048302a4b2a18ec8618116a92cc85ab8e90974ea06c61d1a01c05f1fc2b1c873294aa617d06bc8200224a90c80c32f42a301508150e04f604f710e3085da079061a28f368495a19050ae4434b463790d3c86a88b6e02d602e490e248e264713a36280d8c0d8f03788366c1c8e0daa13b710da486c68a3f079921e39302404c40fd004800123e88ce046983d1d0c4414120802892b4220011040818087a11770fcf075901e041f960791479ba131030241fa009000247d119c08d31c5aa18883d3410011254864043c930d143ce509308496418437dd044c117743300200224a90c80879643d0a1310302414a8026c27e801a0e86844900019a019a62280448f234581a2608cf04130406809388c9242560266c80e44f9479bd0bfd199c0cca033310bb90f7804014495a19051f2e431d422001104127e0e8703a301179728e19321f9e0fcb0200a24ad0c828eb207e901e041fa6864c60ab904ac1c96872843f2304ec1f948d8706c902db8103c8b5206d301b78214a8b7f02502113008bc884a117f0fcf073b90bc92400867a43340341c1a6c0400426c226bd082c0bce15a50eb207e581ef085d807de457d39e082b903e5e1714100112549812048f2247d11e6082a0467bab78200210051254892b47e901e0485680f376160a31bc849807e445b7016b074ea0b926160220790e228e2744250361c1b1e0db706d50604808bc891f4226020a8119e04a04fd0218a89e38fd38495a2e49258887114713a361c1b1e0db706d5022f9117e88a7242709ce214d8fe4c45b0a6d803630362c7f22a18446d32361c1b6e42a503f2216b213fc11a80aa2424d448fb058819e48fca4336034e80ab82b4a853007e460abc22d8200a24ad16160b6e213fa16b074ea3af605c9220790e228e274213021281b0e0d8f06db81ba01b54045e444d0113009b404a0429909dba12ea100512568fd3479ba1f9182760b6e040f211501096084e2130090700c748fca431402d48782a8b92436301c451c4e870c06c38363c0b3c8db706d502dfc2426117a080092d84415221687e9a3cdd0fc8c13b1fc8a2d481f94a41c46b9235dd25b08668066d0333c0cf40cf3827941571fa741bc44b7048010cf48cf743340335819dc0d3606a50355c0cd40d47843b0b7302b8948a820021025841e88f604b5848010cf48cf6467ba19a019a60cd6069b0353c0d5c415f236f0400610b225b82400867a467ba19a019ac0cee0683834d81a940d5703350351c837c864047ff811a80aa2048e4c0582c1cc0141001841e840202350247d19dc86686bf9040060ef107ed19dc8cef4679219a019a6066c066781a081a160d3a0204a1361135eb1640212013210aa02b4a0800892a448fa247911ac08d20bff907306bf884094847a19a019ae895a033a01a041a0e0d2b0697035280cd80a7b426c21a90149484c84583830d80aa04c061254c1c5048fa247911a441cc1afe2423d0cd0095a0683834b81ace0a7b426c226ec0a48388b0c1d040044952211808f009af424e25c04683c100119dc8cf24334019b0199e0d0b0204a267c4d7c10010804046a02a885d41123e8cee4677a19e119e486680669833580cd80cdf0687034581a8c06bc06898352c0d580d6f06b5034e815a4c19f04d9017909fa424a90c808fff02ae02c1c832485e402c522c4908a2860e464d812582db424a90c808b0702e501790179c058a45892183919362284461d21290131e408e08d404c445010ccf4335219a019ac0cee067bbff38200224a90c1cb6e506b3a35a90cd00cd60667819e80cf105920800892a453d052a90d788d7b46bf219a019ac0cda0677019a80cf8091f609f091e8495a19050b5487f21574376c45870ad2843d220792062366a6b44b8242401040044953051818ec8d7246bba4b610cd00cda023502348199e067a067981025093892002c0d040044952186045aa125a0966247f42496846a0469123c9c96091e9d3ab04e0483904b61ae48d77496c219a019b40ccf033d033cc2400091e5c9601f9116a43f2a48388d7246bba4b610cd00cda0667819e819e6392c248106406088831d9244a0c32064928a9d1af68d7e43340335819b40cee0335019f1ca14b59063b435c91aeea17943340336812d60ccf0679a33aa0812362d74ea06c60866a2d9c8168a53e817e40c803d3290751ae48d7346bb219a019a6066c06678337c1a1c0d16068d034981a9c06900685c0e08200219011ffe062c2064a262c081288fb026801578142c92c84597a196814ae16fa08ac294f4363036cc808ebfd2051781d60813e09b2020023d79235840a9079ba9b600b9085bc2064a262c081288fb02af0b2f84cf21c785190e3b9200c8e4b43942361c1b2406d8036f3a6182a3029fc0a840a8703ac1026d1b6686c61e0a8433516ce04f604f703cdd0f2287de45ff81839181e22d5430c01490999410011254862c052b01330401e8a164812212b0083c1146130e3f3650e3a267827c41251124e88ce0477901e080fc07a6430d090751ae48d7343340334c1a340d2603480352c0d5806b22041213e10c5840410df722959d1dc27f909fc84c602912d5f82380237867108d8706fb837fd9ce410050ae43c155ba40ebd80d8c0dab06d7837f80e02406203d3240ac74c2a0e80ff3a36ed0854084f06c78ced17cb22b6a0800840147ff813e80c34241d46b9235cd0cd00cd3066781a401a9606ac19cc023b9103c84a1041d010a808128ada44c582a6c13fe8b16452305b69fe93a3e82a301509eb8c333d0cd00d076a7b052104c389ff87ff839d8806ac0385876216800b041fc27a68bfc0086192e587ff81f990800892a5ff8210b012ee402142310231c61aa33e0475b235c967520c560334018411a9c05e4165d3ff21e9a284d474980d72435d235d91aeebfc00334033580cd80cda0667835a81a740cf3030829ea88004843c03ab039cc1f24077e07d723dcc1f660fb707dd0e9d5c5bcfff57ffc0e5e07493ffb89003a1e87d92ffcc3b643b5c0ecc076a03b903b9c1dbe0eda5d3aba34890035b29876210f1a97439dc1d643fcd505c0427c7a6a3d3459f00c3b10b40352e43c201f380fe40fdf07f383df812ec04561feca15187e8a3e621f7f294f43630362c1b6607011fe90fad5faa42a28200c94394493a9c28725c3e5c0f023f6c04bbbfc28495a19051b740e260835216c00b622e2e0f780fd27f71064046b921ae90cd00cd6035e035a8720618427f6c0fcf7f51092b4320a16c00b620fdf479da17197a9407114713a3c9d1b0e0d8f06c321a7882121b181b1607011fc50c3b07a688d72435d235d90cd00cd603360333c1ad40d3a0308afe4c200c3f921a10bf8d92050f37879baf839461021845e98270287d723ab84dee3efe158e3f7d1fc2840187dd41f7a1c96b8da06c383ce91e6c8da61ea50a5383c64fde9200cb8da1e6f3f730308a17f80eb027d845a58fda5a97435a967520cd6075b01ae87a6a3f691dbd04f60df72f52879d4e8f1145e0a32079ba8c2017248b671faba1ad1675233ab466983d3d1afe061a1e8cae9a914e4ce120c2285fe1bec8fca84e7082e0213e3d3442d00fccc1f7eb0d51fa28e8f1145e0a3203d823d3d18aedeca3fde8bff0308a359d0d688d6a43340334c19ac0d7f066d834286f928618029222b6830d01484130e27ee0802892b5f8b22a1c609a3f20424202418103ca1150250236dd0db88d8706c501b601b5c06fe19cc04948320a249d281086d846d9a2df81b0e06c60326236ddbd04e8f120848a2f051901b180e2c3f0e5f8507de8200a2e4d15beb75815bd3f060308a414c0bfccdaa17268d67435a235a90cd00cd3066b0357c1a14305f420022e4d0bb40bbb1c37a303815b4899b055b81359179e8411062b831480f44b36a4945816d1a58c15c80eb03e5603de024ad0c828f771f310fb751b0cba7546c3816c1179cfadc7d72bec05f670f8a07c7e3a3e43c9228bc14640f5f47a7241ad099809877d29092b4320a16c016cc0fd645c922a9c0e22871246c3836281c540e0a1041a2f58495a19057cf23e3f1d1f21e710a82f83a1dbe3e3f0edd0b0b076da2e4d7cf8a0b81e9a216807d263c155e0a2dd20747c86c60517828c81c1e070c02c20fa580f448f4f42660f98020d68bb346b3a15500cd00c0e056d2357c18ae0ab7179f37b2462b8f5e889721c78200a24ad1726864142d8016c81fbe8b924388a389d1b0e0d8f070b038a81b543a5358922f980112c0bb3440f21550157e2b6a125686415f3aa16c01e768b924a4621849f140e8f90a820a2f05190f8381e5e8f2e43c621868130e3d1842908359d0d68ba6a43340334c17fcdf920a840a877be7040145c9a816d17a60bd205550a38859dc374c8eb426bd099cbade7ca63e4343de3a758495a19050b600b6607bf82e497c740711438923f591b0e0d8a0553838a81c14208315e53e39451b0f8fc7c743dee16dc0b924388a361c1c54e98e1696f82e0c82b7481d318f88c1ef43e2803c92f8a40f3884f6129f0861171b43e0e43262e12c8d0c5f99e9cc24ad113409ee18922e381f07c2d2df0dc34b90d308668066b0333c0cf00d0a743d04560495219017c16851c051d812687c048a8702a08f8387bf41e627bf046864308a27f538c91a19e9aae77074980d7246bba19a019b40ccf0679bdb08495219010a380a3b024d0f7e80f3084f64dab3df6442f386f849d09c64942ce1bd10ce099b373f0f96032023f3c7b9e8612061301d100ec20fee1d3a8f0557828b74803630d6301b560db3038081ff974c60cc70515831c91fb68d7246bb235dd0cd0066c066d0333c0cf40d0b06798f6c07ae23b9a1cec075803202f6b917de05f807f58307974ea3c155e0a2dd201ace8d6a43630d6300cd00cd606d5836cc0e020ffa4667819e80cf00d0a1d31828ac0fd8bdb01eb88771890002d2dd0f424ad0c82bd8742d802d98172487114389238991b0e0d8a0363036181c140db303808ea940ff08cc705158f66009ec3cee0802a0b804f703c9d7a7297e6076fa249d0928a8bf07eb2f4d10b400fdf424202079112cf19274ea3c155e0a2dd200d8c358c06d5836cc0e023a631eada427c41703d704663828ac7ae4bd351a9e027b87a721e4a1db6bd69080304015eae827b80f2cbd394bf301dd1124e849448ce21130112c081e4477210a867108ada46c382bbd179c28a8790c1dd27ab204f60f430cc7027b06fb90f388a2b1e948f5281e74bd4e0767a4801ea341005124e919c424213e999d4816800c228bfe4fb13d3545a5835c91aeeb9dc033403368199e0cf3743d11c0084e0f010757c82fa295014aa70df08be4429081e85a5831d90c309f620cd00ccf23bb0b731725092b436e0382809408b7304a58af68320219e90cf88668066d01ac41ace0d7206bf018410c22bbaf02e50180119360bc718e53a6074d5064043082184517fc2f7957b6819682460deca79f69fc75e000333d0cd48668066b01ac41ace0d7206bd852a80be006115dd783f4d0c808a2b02e50a6a07176180279e0bcf442f90f3c50f100f8603fe3cda878b83e3c1ffcf36a198ef3b20ee207744663817c814563add1e508503408b088af5e2aa359d1ad48668066b0333c1a1404004817aa889104e042108133cc11e4b81f801f8e87e10663817c814563ca10a068eb6c78b237e603d7228bc747890064725a39390e508d870363036480db006de57550b934320a2fb80bf40bf7064b83fed1e7e8cc702f9028ac75ba3ca10a06822bd75b6044e1e2c83ca91ece89eb05178297c13be86ec46ed2376d1b0e0d8a036301b600db8aeaa0cf48cf7433e219a019ac0cda06838359c0cd40d7e790f3c82433d233dd0cf88668066b033681a0e0d670335035f8790c05f003202f21d17de7e262954ed5a145607f81e3fa1b19e0ac50340b983c7d1fa70a1f1538b3898495a1905198e05f205158eb3875ba04584457a2218089c3c591e31a16c00b620b6603d8a1719145e07124713236280d8c0e0a082022aa8579cf05574ea3c144363036cc1b960701038b0f14d145e3d7a6a7a8d0a466b035a80c20b8c70c23092743c8af13d13d63cde747885400543040191c9687264727a1ca11b0e0d8a06c7836480dd40dda06e981b7874c23c384555047580aa809b604cb09c785c9a816c41060bb342ef04e69e1001dd10fac07f8074783b281e2e0ffb07c783ff81f8e8aff1d3a8dd407828bc0402f704270281aeeb678023c020a068f010125488af48328227c0938906305ef12f887273c059d4b2e9d4200c8e4b47272361c0d8c0dff038b3a53856d237fd0e028d8703630392c200ce90a3f8e85f0213f0bde23810bde21390ffa466385e391ace866806679fc78495a1905199c3b551ddda28d80a3c0a3e039b039bc1d4c077c07b781ee01f0c0f8707c581f181eec876a457f825d80a343ac40547aef4d3f8e8ccf4335219a019ac0d6706bd852a80be010920308a3cc9775eef2276c2853a053b0ef1d19ce8cda035b017c023803bab0799227ac3c741161115ebb8b0799227ac0f1cbab65d77019a00be00d671dd7861185c9aeec50bb00bb203a303b1c1f8c8ee7457f825d9d944b5a01f9eeeba770c19021f2eeeaa23803b8b115f277c77093b8d42a2025d81da60e92076b01d980ee20ee603970397820d48db746dd21b791b0e06c606c901c880e2c3aa554a6a1ca06b18042c063faed856a7205111da53b4003c0bb85849524194113e05f0084e3ab993be1398873bbb788320219c52e1c866805ff218085c9a1c581c8e294d5ac60319c311631fe75ce8b935d212dd200d8c358c07238ea597564042c1d2483b4c0ee20ee603970ed85143e051105138a53518fe8ed25d2187689da2229e8281a867a467ba19a019ac0d0706b3819a80be038735275092b4320a16c00b620e7f03ae03c2c1f3c07f607f781f811dbe8aff028d02e2d0e22bac21c4d3b4244bb0edb9da0039d9d99410051256881b0207011901194093b03b003b1c1d5e8e92457f814683f80249a1cee0f9705c9a1905763a8bb2064b03f191dce8aff028d09db90e448e4746c381b181b0c0e261ba802e4916e69db2761e877c07c383dd90ed48aff028d0eb10728cbb121d6d878e84f583cc975baeb161db6851a16b4010051726baef44bf8130009820f12077faeb6c75ba3ac50775a1161115e8eee44430113813d63af604eda14f814cceba20dd88dda46c3836280e2206dc039338c987e7ba2f86bda35f919ac0cda0335019f1d64ceb350c4c3b690a34e8be0d788d7b4334033580d020d070335017c1d0fc19c571dae39a759c94aa435e235ed1afc8668066b033680ce2066a033e01161759222be0be0e23e16e6384305c92446c4e3c10011254888b02221fb29d5f08af837c237cd1b0e06c606c30dd41d52c24a920ca089f02f80605425f0906309391fa0093904584457a222c08887eda1df40f6f03e883e9c1f268ed65d24ba9683ba216b87ddc24ad1b740e261ba78b928380b74a85b702a9c17248adf4a438e268495a7eb46e9486c606dd038980b908b7e05bfb86c857f8dd207484ba75036301c05d29c190518fe8c7e461f143e8495a190516fc0b7f032621281187c8ba2155e2c7a1b0c8d8b43642a6bd1b0e06c606c901c881c9c0e2e70d50b6e05538b1e85c92429857bc8400677c362d25ec86c606dd039386f1a43361376060042642359919ac341a0c808d6746b5219a019ac06bc035d338d85538820d464428c9bf3c359d0d688d6a46b5a19a019a60cd60336019e80d2006ba06990a4bc6394100517268adf456f215501554377d1767067a50cda19a10c94dd4115fe0d8b43633a428495a36e9c804319cc45c36e81c4c0e4e1c6410cd82c10e0799f64e3b9c7fc133050b414580be2d23e17cce7820c828e26072720d89b010401848fa526c48f4e094894c25d83f10ddb60e228e2646c381b181b6e0db3729104004495222bd08b0888a02231fb2841d9bbe9cf18266cdf74e7b426c4d4f0743026be0a30051a07352e01872f4e7a026c4100108028b9344c3026a8082209870204a26c80f2c883a041d81078178c1024040f228590a108bb343d0a1128155c041c462f027d813ee26d8023882c1c17248fde45b38b1382002de5873d007744519814600ed08ed244c5b6e882c138e9820021161629a082702e504c8820022479123e88460415040985ff82f2860f4df0020043e580f00e76209e809ae4515a13589260d67836c01b79ca4413d1cddc24ad1726864146c321b111b1686c846c3836280d8c0d92037c037681c3e0e3a072b836e81ba40e4e07170193117668a661c7f018c00cc0b93513d084a083ac0e6dd1eee39123fe539771cb68e6c87224390b7251092a4320212600934064403230e6900ad48ad3454f8e6990cd0a06608008ccf7249040047ff834d91a6e869c469da19a019a60cd6066d033ac0d3c0d4606a70356c0d040d3f06a581ab01ade0d6a0343015c00b7c0611430822ffc0bc80bc705e5026bd135c8a2b051501444144e0c3a026421008153e082a1c39211f816d68b2f70710662066303ddc0800864046492e4480d788668069b3927854f12e18afa100682dc21ab86d321b511b0e06c606db836cdc77c38491c26870a46c3836280d8c0d8606db836c81be407120387394086c381b181b1e0d8606d9836a84e36125222b612520802892b445fa22f9114e084f02502252c248c2d69c77c4f206d3424ad0c82851e051f0a8f848f2e4ec48fc100512568927424a2a5c9c33c1001125484680469923c85b7830f82c9424ad12740a4f68fb06415c05a2e3919260a661c228b778200224a911ec488e084410260800856a4569a2a7c157610260c80864142fe017f819248caf10d2ae02d0c98853e02e2030f86574a06c33d4331dc68424ad0c828b6e70b7285942ff019010cd4a84d466b0181944e419011a6c869c53f5a19a019ac06bc06b5018450bfc9eae66ccd3e65998128266ccd39616fc0a66031886608320217900c0c13340ad105fe1beb0c9283392339d19ac0cda034e01ad940c4df6824a4cd999f7419a00d7852aa0d8c0d8b716f36040fd68dd2c81dc19c919ce8cd6066d034280d6c7ec208028a4f0294043b5223006c671a904014727290290d8c0876043912ae86c581179117e884a6b9d38a9030829fac1ad48ad3466b02f388d142e496f1a17220c808bca030302f1c135e8d074685a19a00cd806bc06bb03249193631ca1cec075803f438aa8200a10e1c59c4309155e4bae0874207a130e0521026c2cddc4fdc1001135e84d84267179e9c3eb8a793d522f2888643dddc514146014661e8a1ebc8a2e0f4d06404308a184117fc0bca0303168585c9a169816940b4603ff23f6d1fccb7bb5c2a218d05cba85ea031121a19c3e818450c208bfe0495219010c0c0bca04d7a341d1a148668066b01af00d300c92451b8147053dc10011ace8d6a433403358199e0d0a04d7a1361133e5e7a179418420800841604138aeb8607018411336d35e704a128218fcb86618ff0c7e5c310c7f846fb78885c9a19050c620c666a6b0b934320a1880187c0bb34318064c82fe04e685c722dfc16fc04a0432628494187c4692172687160723831f918fe8c6620b50d6a466b034298b2424ad149e052604a78973d291822fe149e2a3e0b043e4a125686414529025489f1c13d06fc418421ebc8a5f1e6f0a77090025a0830842c1c2c54234c204c1629123ea15d1a970b4a0fc9064142dc02e490e22871246c3836281c960e53032622948187c2e8f2195213f0c83067a467ba19a019ac0d0703353806938c94398495a36e81bb604a04299022a84efcaf795e741c891c948d8706c9036181b6e0db653bf07f443fc01dd1609a401a6f5e8532434b0dde0379027cc503cd4f1a9ec29381726864157738c13457bc064c4493a30fc0db08db246db2361c1b140d92037701bc41c9409f3063fab974418e281e0c828db7436f2361c1b24072203940c53831f4df6c24a41e4113d63cda1a1c0d134dbf0d6746b5219a019ac0ccf068507fc9a9ecadcc495cdf60495c16813ec49da411be128219ce8cda030301ad83084297c670e0a8f4493a456c6f9cddd90d8c0db30723b778820027fbd133621c744d7a8a5909881ff2041d886f84bd025ec26b419e90cd00d674ef9063451a104b80919064158268a49c692a864c46d9a2dbd454c1868639436cc0e02ddf21256864146dd038981c9c04a04a158b8e836c236c91b0e0d8a07070384c161416461b0e1c8a125694084866a2dfc0b74128213f48bb709fd07485bcaade4d14ecdd521234853a091d06784679233580cd80d6a069d28188495adcf4320ccd99a134361c1bce287a09408481103d0b935ac60de085f1e2b7e0802a05b5ac60155815bc8560103d3750024a2249d11becea2092888df4ef7092b4320a36e81c4c0e4e0866a172116de05b86e7737506ecb064047ff82cb916568cb20b7d0c5602ae0b2e8495a7f003f5a374a424a2249d0d8c0dba0713043350b90894e025904a0855f02afc17668aae103d0a7a0a5521af1255890366e9a10060b908b7327a50873043b881e836301c581c8ed65212568641471521c591b0e06c60388836e81c9c10cd42e422dcc16e410ea0941040044952db7d14f4053604b7025ac6dca3706423001188118c08c7072d81d281d4e0ebe03b103a796e0e842c043703aad0b043716436303898529e85c8427b016f00e98b53f4695233680d50d5020e02071604cf014211a4c8d2a4334033681ae406a8105b0a2ad0ec88ab71ac60ade84cf1fd1873b024a90c80b6f9451d03d5d11ee36fa5a9e2334919a60d276b6d099e3f9b040044952db9c0938b5b1033d233dd3f408668066b0341c1a9406b106b3835b80cd435d0135f04ce0813085e0433908f8320219200e82075e0a03a5a08900419016aba368345f7017e00c900741074303afc0f1007d203fe02e58190e0c8b07b3223dc6d68842c04370d4f11f6c8ccf46692335d0cd00cd30336033b81ace0d27068f0246d280e88d6066383d4913de0ffa45198d4fc358835a41e7d0400448f26e0019dc8cef433c233c90cd00cd3066b019b01a340d2606a301af01a960d6f06b50342c1a7414074840a26bd09b08cc70537015f0099804ce07fd26b101e7cb5ab0204a3d4913de0c3a02350105814660a1342c522c5950b40b67056902e491f6cb6044db136661b340d9a86cf835a2074f839a9b05410b010bc086704370d4f1199e8cd2466ba19a019a6066c06770349c1a3c366b074f839a9acac23ddacd439b80ea4d82a10f60e5a6c15040044952d84510bc086704370d8e111ee364b443f021fc126e1fe8427b0399909980a5604e92345d0d188cd3066b0346c0d2821745a9fa261c4f7c24a90c80b53c4667a334919ae86680669819b019dc0d27068f0246d11a408d61acba28e86a7e04f60f31073407ab813d813dc353c4797a3c69199e8cd24335241f10cd00cd3066b034481a5c06a106b38345c19ee0d0f06bd852a86c348a5a0d77a29ed1834120c04cd89d383202423d148e0a7b452d832493d2c8bfe04e7860e9ae086c746b4404f60797a6048292a60626b7e842c1ae08d8056b441cd216e657ce08029f88043935ce9af42674411e635b11ada01001199e06bc0204a52a808d4091f5140233bd0cf08cf24669833580cd80d4b0359035bc1ad40d0b1ae789af82002247937000cee4677a19e119e48cf343340334c19ac066c066d01af01a9606b206b7835a81a160d770a55026bd09b0a41c1ad2a11a9ae6c21d840f4100113161404020b013101794060e43082a2201874060042ba0b1684952d6f83204d675adac147014740f57447b8247919dc8668069303178509cd6887af419a019dc14952fff092a4663885a44838849c446912d8820022358123ea28046772262c8e44267c204c2b1c0b049b5611ee091e4679219b01a16d4f610bc086704373595848da234811ac108f44f7b55e873b358b85c9ad630529a8c7f456f22b7d17b405e11767188d1727040044952190108128ccf4669219a919ae86680669833580cd80cee06970349c19ee0d1e1ab3a147014740ef707b701f081f140f7247aba7f31529e88f703630246d142688d6031403d191466a5366aca88f71ebd092a448da234811ac09ef024e23d79133c7e8e0800892a423001188118c08c7072d81d281d4e240d474f233b919e486680336034981a9c0d0b1a9ea10b010dc0eab42c10d4fc0e9884f6136c017210b780c5e0b2d0a56026628aa84cf09af82002217810ce1026172686414633818c81766861e0c990fdb42d08fe69a9701db9168e1faa0b400b4b1dbd04b808ee891e8320ab31d16ee8c930653b5078495a9db0225286c606c5836ac1b660721024a2249d4ef634ed4200a24ad0c82ac6d5a82a241841d004820259023b90b9084180389236280dec35064649819505cba31ba4eb0294e125686414250236dd0db88d8706c501c441c3e05c8459b032ec5c34cfb869ce857c0894a1b181b160db3024a2249d69d6092b538382a3d41268672125684b1025029c286dbcd3947e9c8390495c331c68c487801a4a224ad69ac04a046dba36e91b0e06c6036c0362c692ad292234635aa0802864153b4a1b181b8e0e26072701cb02252b4a719b6a14f86948aee714938241816fe349544b522e390db08b6f06c3819311c2c34b80453822cc103c847169690b9346350198117ae167a17268bb3455927bf83202359d0d688668066981af01afe0c9242ff30a282d10fca85b702e3916fe0fca42d10faf83ee216887f343ed90b441fc61b6e8dba46c381b180db004944239011c420801e8a20a2100668f20a2b027a0d23c1eeeb47a08008640454902a4c0f6c07d003e422b3d4fd68d36434e234e90cd00cd6033601af01ad40d7642553373151f04e2151f2ccc45272c3f8320217400c240c2603a201d840fb8863846b9235d90cd0066c06678342c1a740a2b0200213d053d01ff204d7a102508482b4e0800864043ac0d10d0ba005d1030903098184e074403ee23f6d5eb2063846b9235cd1aec86680669819b0199e0d4b069d0d0980fc4854e02c522b3d0ad4883f02080409851581e0009e8d0fa083c083e142d0400432023ddc684030ec168ea2a48152607d003e421f311f368acf506b034d91a7486114334019b00d780d76063b218e91936857a0b02112953eb250e52342a8060bfc9f62080084014495ad0151b0e06d8024a2249d119c09060242012811b7486c606c58207908e034084549015280f9087cc43d2216916a74b4751f5e85a40fc9092b46db81b880940840145c9a241816fe092755e721b611b0e0dfb0707038581c7e058402ce22f6867e088520ac5096a4848b372856381d619ef424ad0b04294f4a1ca9f590d8c0d8b06d9883d94e0e0da65049912a875b2c35520e41fa00802892b4973044a50d8c0d8b06d5836bc1b660dfa06ff01c040e2c04944493acea0673ab39808200207911dc84810242010a8109e04fa025022b690db88dbb48a2a36281b1e053e06ed0374c23ac078007bb83f4d14560cc703f2246b01ebc8f3747e52168014ac04cc3fdd0f5f43d82168106b410051256847113b4820790940842a06dba2b691b0e0b1b45e733980200a2e4d103c842a61c304014205020d840b60ada4563224181214299150e42045830d032490c5431ca0c828b77424305111ed72be11257092b42410297c94ac17f832943e390f7c8f7a46638168168bc100112f4097b04bf03bbd438e89fa508006848320a299841b0a9780c8305300c6d053213d082a3d66d62e3a58628b6f587f29670c8330b01e6f0641432a019582c8424ad127404a118a4a1988198c0cc70537029cc14ec053c053d0c54025ca8fd358b2ac71063b00fce19a48cd3c1f5e8e76663f0761082c23a6d0d788668068fb335846f012510db08db246d9accad1b0e0d8a036301b400dd006ee0725837280de20e36038f01b501be60e26652b092b45c9a8a95185e0bc605d9accac0928846e02532e04836c236c91b668db646c3836280d8c0d9207258394c1c4c0e4a64fd323d193a812510db08db246d9a36d91b0e0d8a0363036480da006e8037601bb81c1c0e4b06e501bc40df80e13071b01c781ca606d406f9838981c940b0a193f230bc652a07e80495a2e4d0c82b2ec42dc02c7d187c062005c72a7dd0c988bb3429f0253c5a0c3199065f0c3dc63f4cad912548640595e8ca6d659214aa451d028ec0f6c049a07bd21ef95d7a046c196ba19a0199e1ff218b22442cb884347c1a6c09fb4b8aa2618130e09aa021b010c01e369b9f05278225c5a1e1e62080086bc46bda19a019ac0d07069b019a862c88a9205498bae8567c10010c80897a04bf01de81ddeb1c513f7040043202cabd12f4077a0777ac7144ffcca6d080086405953a2a48152607b6175d27c584952190165468a3a650b0640464921af11af68668066b0341c0cd4c5920c808f4603d203d3d5d9226fd192504014320a305c0a4c0c3f031082a3d53ee864c45b9817105afa2e9a4603826d80814b2f609fc8d1f4348219a019a60ccf0342316485c9a19055cba063e45d9ac664212c2edc1174064c8495a2e4d119c046e046f0253811be04a6170202ecd1eee06404320ac93c192486bc46bda19a019ac0d07068f819a80d1c07a6592b230bc2194ae5d43630a7dd1926b036080089ff427f225e8451c850618e63164832023ffc0c240c27030a03d4d1fb6aec3027f21a450d248cd6066d035680d4c0b1342c5215382db424ad172686404320ac134616c31f94467011b811bc094e046f8129812962e04177c82ecd18cc2e5d463f2b179185e0ca605e98324c5de4aecf46c3823bc12140da6037201ba80e220581045d22658171c844e0273016f0641c32024613018501ea6ae5f0f69092a4320228e814760f46478da1ee909fc8bff04c381a45283e26fa125486404649235e91afc8cd3066d033f80cf89f020c828494436c236c91b668db646c3836280d8c0d9206c301b401c2c0dbf072981b501c4c0e4a109282a3d63c085ba03262bb5d0908ba6a0802864145c72a7dd197e2e8f17680a389767c24ad0c828e2a4715abb9c1b0e0d8a036c01be00e220e1f14be0494820022a48152607b6175d03e6d5c823d6a42f4324a15fe31b14715238ad0e2c8e2e46c3836280d8c0d92036c01be01c340711070f836e80d90049454c7092798c621b611b648db3436d236d952ee8d8706c501b181b1e0d92070f0392c1b7e06fc06f9838980e040e4a18cc82a3d62be846e6329092b4320a254814a4143e171d092b4320a2538094c0b8e54fba32ec5dd6a9ce12568b93424a2249d08dc094e046f812985c080bb345f38c5e91b0e0df706ff81c88156c2d8718fd04014320a36181b6e0e1e14c88207910a6042a18b602e39170c8cbe065dad9f8389238991b1406c6037e01c04156c15ba58c2bac608009ff204d7a1361133e8b4608028b934320a14f80cbc064c56c482ecd5cba8bda05f3830f8194e056e56c5095382be0c52c972c30fc3264badd133ea4ea58c22eb11fa7092b4320ac3c10a7c04a604a901498149e0a5204a78b418092886d846d9236cd1b6c8d8706c501b181b2406d00376038381c960dbf037e0384c0e3c06d40713039280c988caf1891a2b1c25ca92e658c30580117f0fff1890284943f342c28623a4b96177631fe0c82ac6145c7215f019760cbe187f0c3fc61d804f40200224a91f2c310a440581018126e074414540e7287bb816046208078003ac0a26c7d7c1ff91fb68f2b47a9a1451378c9cdc5c9c2e4d163e85905829a178418fca9b642f5013b808028581045d21569081422ae5d66aeb218678c390972cc3a00fe88fb242d207ea987283eed167e3f7a0b44815a61bc0494446fb0d2856f22b6917762ada0db08db346c381b181c3c0e2615398a7dd0b70c34a0ec88eb342d00eb683f223f4d0b403f2a164c2ee718268c24d090830b60547a14a825cab0bb4237012511b648d8a06df8c2c40c82b0ad576801978326419055e7830174326216e9821437cd5e7486c60237036cc24a4160908ac190119248c0e42f930a145330bcf108dc0494436c236cd1b0e06c6036801b51829430c8329419051ffe064c580ba11b809288db246c5036fc5da00ff743ed2c1440b483f5e0c828927436c236c91b668d8706c501b181c1c0e16071f836fc0df80e13038f037cc1c4c0a8f429504b955936857c18390c1e00c98b01742dd30688320a324c197e29f7459d216e02c2419050c50065e0326232680b740b8e42de02cc860ce846e2cb130654563b04885c9ac14c5eac2f5317ac8c178178c2ece172685d2031b2297c60ac89e606070b42432041e710f3485a40f4308df4f1108935d29064143262c05d16ec59621c96a94a46c3812100db0249e0b74302c18210249d1b64a30f607f0401424202cd972e41005172686d846d921b6959368d8706c50363c15fe0d86037e01c08103c8abf17b102ecd156c0bd20add0fff05858237c169c849446ab236c91b668cda06c501b181aee0e13071302e3916640fd342c8230bc0c48208518e504014320abe38124e86d846d9236cd0db48d8706c501b181b1e0d86036601ba00dd806ee06f3837bc1c2c0e1e038c01c701c960dbf037881bf01c26071e072981b501c4c071a040f2193119342ff007e9a1fa17f0419011ffe0bef02fc03fc95936afce42be02b1c157e0c1b5779235a916160cd606a98b4e87ff8bf6d0f80ac9b42c12fce85c9a3ffc5f4c2fce03ed216901fae88df05bb0bea01766856102e1059e8200a16e859368b8e57e28254d11be2ef2442908ba8200a24ad17268c1704a58225c09b42fb017792158410a4085605d9a182413bc05345550a27c9188e0cae42f00a0b93c4216605f502795431201649195c85780ab511e10623059287ff82b1c157e2ef242cf22c2c11be0b7602de02d3912a68d52433401af00c808c9257a22297c5f2485824e5b0fff03cf2303d6b3c2aac5d9c100512568641424202428103ca94a06c32362d524e064c46c381b18193406d8038883948092888de04a70bda8972c19015eda0c7246b921ae90cd00cd6035e0bd111ad40c92465986108320218a852ba324a171c90cd42de015f00b04bd760c80861206130c7285c9a47840adc8bba02ee22e897a98bd585eb204f45ea107fe47eda16903ee43e391ef485a41ee50ffa47db216903f64bd110cd00d6706b9018450c2085fc1174230bc410a0bc706390fd3832021af00d820c924303032dd5ace0c5b1ed70641432f2f378200a1be1209037ce08028641578d0249d0db08db346c381b181b0c0e0e070b01b501be60706071302079151e8cbf059d216790b088852055f8bc790b702e3a182e08ba445f211305834100512568fff0242020791b0ca92706c38bc2d0db0071102cd01251129c0b8e0fcd04014320abbc91b0e06d8037c0249d151e8484065f820790d888d8e5493836281b1e0e17038416198200a1c891c948d8706c9036181b6c411208028d86070703858103c858402420b3b85c9a31985b562ede17670e2a438b238b91b0e06c606c901b601b7406c853bf061e16fe063e8320a36cd536c86c6032f111985c9a19050cbc0cbf14db231f917a6167a0b7459621726892757198a32836c43d7d167e1ec21e9e8b3f1e9d049c452b8a1383f222cfc7e543f6d167e3f9a1e748b3f0f390fbe459f8fbf87bd22cfc3df41b1882041f210f988b3f1f3704004fe381025131613625b0caeac25cb2c7416ef22a3d08dc2c9b092904015744a102808dc0494436c236c91b668d8706c501b180da00e4b06df81b501be60a8f5749a24ad0c828c9305330a7dd095008ab117506414326216e8286e254e0c3c1096195d0b934633831f90bd4143a1256864157020b9a519262ded43180af1058bc8a8f446f014c414cc0494436c236c91b668d8706c501b180dd006ee06e5037580de20e3614fba26d813e604a805b98b5dce784b8615c668641572ca4101121406c60388038981c9c5bfe09fcae05142710c61727081e45c7242846c34b95d18ccb30a0802ae464427ae5282888289c3d1424ad5c76049444a70252c11748da646d52361c1b1e0e1e071396488200a2079256e244a1a9c86681a9506404567a9c5d1a6ca7eb465992f08320a1b611b668d870363038781c960e262dff04014320a249d0db08db346db2361c0d8c0d9206c3038381c2c0e1e0725838981c94081e4326216e8171c8b8646330b8690c7c8c3e0b090c6602b08b3b85c9a2ecd5b348e2a4715a1c591c5c85ba06c3836280d8c0d92036c01c441c3e0dba03640125157fc249e2350347e172685d216f68b6690c3c05ba16fe0b03431f4b6ac212c0cae4b13039491ca6872a46c3836280d8c0db7071f836c857542dad0929092b4320a324c5826865e065d82a3d1be68df64363036481b660714024a225385c74100512568b934320a9cb458e820530547a2079593604944493a2378129c08df04278241c090810cd45c921b180e22871246e581c581c7c072106c3836280dd006ec06f7837585b7285d214682197863742e4d0c828bb348652265841648ca602730324c09b42c9f45eb2c918493aa644637410050e448e4a46c3836481b0c0e3f06db02079124e848404838c6e85f3831f917b6872246c387188200a19050c988e4b4393239391b0e0d8a036301b600e400d8b08200a341124ea8e218dd0833156d061e02fa0c7f85ed056e96b1812511b6686c606f982a3d0f000fff16b807e68320a299814be064c44f98329c28242e4d0c828c1704e5a271d1954812609d826da5936857c027a03e580fd00f7703ac0a2a097342bfc3ef419010d7806c1247f0c324fb108ce046f0237c5ab24b96148c0521091b28a100c008ae7162d040047e9ab49c5a548514169a0b52c5a468a9202a501f310c340c7648d4858a832023ffc0c240c27030a032181fb68c7646b9a1ae919a60cd603480352c0d580d6a027f216291626853802db22b9815d418460c808bef02fc01fb10c340c76435d233581ad42d1018370f5307a901e91691c100112f4097e108c878296880b3205a2e2d1c027a01d6051503ebe158e04f403ac0af7059f4b3fe12548640451b828e81ef48f46430d22a182be2719836a0375c1be608ba44e3a13b0547c184157d412f01acf092b42530293c092884da436c2361c3744b18458e80a8f564d89c6424a410051fa68faf457f81f79599c2cdd167121b181b160db3024a2249d08dc08de046f820790f4c87e44242014501f94a7d8506b27088320a37cc1c9c064c4657acd782930293c0f4c8791514ba2ffc964ca7dd151e85b8029881f911ebc8a2613ec217f9370c326814569f620c828e260727043a85c7414503d341905583c2c3f5618a329c31f424ad12740781597d0beb18fd2a055961092b4320a2e3912a4094e02dc016e8151eabf50627a1931099405313f83092b4320a1251124e84a604a70a7a50d8c0dba03880389853ee8b8e464982e1953228bc6535f040144838214c13bc14d259301906092895d60a0906d846d9a41851b0e06c6065f8392d09f4100512568b934320a1251124e846e046f0253811be081e45c924335120e071143630361c1b5e0e3e07238a3411b6e06ec06f7831f9582e85e815fe0324c29a424ad1be68df64363036481b6607144e5d04015630844a54ed806c606d5836cc5898849455f3810284ef623ba125684a604a920478495ab1450d8c29f744a7016e009288db246db236281b24071e072524e586d9838f81c8e049455d7863e8200a2e4d0c828d8b06d9838f81c8e28d0440f212510c7c85d2032a29dd8495ab0d90d8c0db30493a12c409640a8f50450b8e8495a37cc1c4c0a8f425a0b8e8495a43dc584286c606d989da4124e84b10547a37c91bec8d8a06c90386c0e280b77171d064146f9839390cf424ad1c8e8e4a4363036481be60db64e5f0b935609a18f90ba4313e1256a8d054db01b180928894e53ef092b43912391d1c948d870363036481b0c0db7070f038981b6c04944493a253853225922186e8ada080284944493aa64453b6abec042789de8495a36c91b668d8a0363037581c4c09cb42540b8e8200a214c48941841196e94a11acf092b424a214080c7c872246c3836181b6e20e80941040155ec092b83140a47052ba0fcf575d09060242012811b6e8dba46c381b180db00d8b0c42881e8495a249d0db08d8706db838381c2c04a042c202dfc59d41005125686f846f9237cd1b0e0d8a0363036181b6e071e06d98391c09288927431f2a774103c848102502237811be313e5600854005430ac455d44125156de249e1256864147ff8a6a0572c85b102d903fa955ea0cce03fc2315c0f628c5607efa2428124ea8ad1675040145c9a3ffc570e84c0026103c39199c1006478ba1c9918ae0d8a0779a1bd050d4acb856dc8cce08032392d1c9c872846c381b181b2406d806c581b780928892754c88adbc56e207f4462f0f6b9074023782504315c18ac1ec2565e24ae1ffe2b4407fba315c0f64840145c9a19010c828fff05e30315818a407f046492242819340927436c236c91b0e0d8a06c301bb81bce0e0e070b038a81c9606f1050da28791766864c44f9219701674859e42c222158189404722c11092b4320a3ffc1996066403262392d1c9c872846c381b181b2406d806c581b780928892754c881fc118bc07b254c91040958d04b95199c100642d702d6817140e8e07dda3f7908008bc705e58a7c44fd60acf4204a1538107413f11f8f0bc705e5831584fd612e542d702d581f648e7b509d0b934320a3ffc185c0ff6466703ff918ae0f6a5582a2d5818ac3f9e18ac0fe744850249d2814286e1fa4abfa1496281e55deaaf50972a16b816ac0b5e153a2a2a018ac3eca1ffe0fea45ab02d781fbe8c560ff1092b4320a3ffc55b685b002d883c2c1fd48b8e471321b181b660927556e81ec512140fdf462b2adc862b8a7a43fc410051726864047ff8aa7d098004c2039803c3953502ac80779a316c19248c9a15650a7e83bf4317852721e12125486405550a24280f088bc702f3031680c208c9246b3a35ad193406680336019e81a2c0d321553828690a54053e052f84f412bb40eee425081de113ae849c45230255c144e29ee1bce8dea46c381b180db02a44092909274a05050e8495a19010c828fff060b8a83c54e00ff7462b81ec954ee0927436c236cd1b0e06c606db81b880ddc0de7038e0392c1be60bc6062b031480fe08c92464d019310a620a1b4547a27c90a4c04a042e0842452852060a43650fff0485031583f84a2a07ddc190519265bfa205682160c808bc605e3818411ace86b443340334c1a34069014540a97518b60c5e062b832491f7687f4464d2939827c0190151502a3507dda3dad544804944493a2338121407f4462d0324919342a444363041012056047107ab23f79410a0c37052304fe8320a36e81be60e4e1517064c82002a4e93f8e0a27022c226b9115e88270fdb2222c2644190118ac0c520649232685442aa29544b092b4241014c4094084a6151f2a2654a7a1609501ca890493c12511b6686c6529f0a2b527504014320a3d6d1f64890a0493a1b611b0e0de706fd838581c96064c45bf014c40b3c8a1e442b056294d38a6a053a8aa0845e30a7914240a34253d62a04024a22f194db4a7e94ffc9c64223006c606c5a0f685e303178535e29b614ef0fb285e382f2c4fd6a13a0c828df3071303938151e90f8171d040045e382f2c4fd60acf42090ad386dd21b18178ca3420800886a02b52105826c42f1818bc29af14db039ed0928a991124f047102380c4f8200a24ad094089124237036b94dac207a178c28d0436301b501b740df3038703898535e29b6024a2249d0802892b47ff8a6fc103c846e14dc8128109041eca0802892b4427812040940894b11752972423701604894c2e4d0db08db646c3836481c540e4a519b0b9346c321b211b0e0d920391038b9466c2f1d426c100512568fff14a6aa55c0d8c0dba06f981c380e200e2614bb81251124ea98e14c881fc118bc298403d9220790904a4ee0802892b4242293d8200a24ad0c82a959457f8a5c8103c848102420a5f0250424ad0c828fff024081210120e04a043d922538094c0b8e4547a32fc5c3436d952cc8d9205f38392863f424ad0c8284944493a11c408dc04a04258812c8151e8b8e432b0b7785c9a1b611b6c8d8706c9038a81c940bb342fa0c7e835e219a01ace0bc70c21092b4fe028e185c9a36190d908d8706c901c881c5c188d18fd05822085058041d70e47146822f9c63f4100512568e4b472721ca11b0e06c606c901b601b1606de024a2249d103c8906023704a08fe389af8495a19050b041439523109f594e32064c448302df90e5424a9148c102d461b8283c14ae04fe446b849c8495a36191b168d87036301b601b7404944493a237c120c1282143e0a8a028d028bc146404004320219051ffe0bc702f3018411ace8d6a433403358199e0d0e068b01af01a1406ba147383c5c1d1c07f807fd83ff81fee8f5647b5a316c18bc04d644d7a32490fe8898b04c387fc819340b560204a26c81f76883b02c10918809d4064c43d0a2df84db017220c808c570629031d925241e8a0908207a092890cd44a711298495a19051b740dc706f9838981c9c064c453302df821220a8f509284a0887705c885c9a1c581c8e0bb3463f22ee831f42ecd1b0e38aa16dc0aa705c921c450e248d8706c5038181c144a3208028aa7023882b690854207a1ffe05fe05ff82dac111e422e0c440472031f212511c948d921b6d0a174535850a870b2361c36c4317859741448284443b85c7439d81f2ea26e0c808ccf43352a1350cd00cd605e3818181ae40d7b4f870d7b19250fce142383f4d198e286b5442aa2411af68cd603351ff2852b849c83202a229178e060606492326d444ca134ff949f5c31c4190119360c9f162d2879143c07e4832021790178e06060569a32491a748c9b0336035d831c4a06c35e4190150e20ad3469d29fad0cd80d7650bd0400455d817904fd6284d0b8a056a942c818451ace8d6a4334033580cf4069c0ff90a1805096a10a281a27a941a5060605e3832490c3018e2164e2c1e199e866a4334033581acea13e211a886603352834819ac1f940c231ff215a70ccf540b866a820024fe525be8abb2e290b0b022b09f9050380fd346638184527f292df46b3a1ad11ad48668066983358199e0cdf0675819e80cfc0d0e068b0356c19f40d1306b781ae808008abb05e5810250c74a297020a020ac082c053a0535829bc0a2c0a260270826c93ea417f1409c19a01a6c0d6713d506108334033581ace0d7b4fcb064042e509fe90c18060605e38179015a68d36469d219a00cd806bc06bb0324919360bfe02ff018e00f2c8fc747fd8160416dc089a4fc5064053f582b4d17960fd34663818410d688d6a4669833581ade06ba031c28a5d3e1434d90d388668066b01af01ad414aa0c2127c113ed0fd3845fa36991b4e8d8706c5038181c1482d24db2359e198e125a3fe5122d4dd726d91ae5103b48ad89278495219011ffe05ca02ae02f2c255608ff031c211481876864e03210252816f69f02159e9702192511f10c710c9b18770a2b1fa7095f0939040145c9a12510db08db246d9a361c1b1406c606c3038a80d9406f606f98207917668a8f48e3041c8515028ac3ba4181864941790569c10010ad48ad3420a011610bc80ce7497386108495a2e4d182e05c004b38869409b486461f9e1932172686414615018582c84100517268c17040f22ecd13e405f613c5814d1134c143a09a4085744ed0bdb8200a2e4d0b208b1f42f089dfc12a688330577055a8320a19500a4c189a0c0c18421256a7690250236dd0dbc8d8706c901c440e500b9242e429c7c320c302c30842e4d4ec619061256872253b0912a8200a362c1b660927424a21204827430a8185618fa12568e47472521b181b240e2606db017210964249e0802892b45c9a1905225286c606d5836cc1b9e0e3e0723882cc124e84944240812c8090404b00477217210834071143892361c1b1406e803760392c1bac064c44e5226d94e68063e463f22ee8627c19050c600cba026a04f093840c9290430927882484948495a252c0950049445c9243b86d9c9c807e9c1005117ca048040f223b8109e124a0a343b6e16de058e0326232ec31f483d8493c12c0250424ad12968a7e125486404567a34d90cd0067a06a701af009388c92447d018b8597c2d787e9c361c1b4c83da0bfc1846125694394493a129841ec864146d5244611b1e0656233b06bc46bda19a019ac0d36033507fc8b88436181b6e406208e40b5a28730afa0fbd26ea03f101f844dc2a0c605ff08b5430842ffc4dce0fce4dc306404309030980ffc8c73466392c9866388318308c1001125484e144df210f84d9c28a876dc4930ff941c4520628c221b141b1208028b934320a41092902246203630362c1b660dde0379037a81bf40dfe03808383c0e1407160719838f80e420e4712f1a9a61136e26ad46498936d0a50097f0260820580ba80bae03bf22a3d48f80a5f127e299ad2894100517268641432622998151e8a4b0527893cd223008be445fa85cd08a809c6027101300098405d405d7092183bf4100512568b934320a939113ce2666533e0193114cc0a8f4a3c014980940911806dba1b711b0e0d8a070d01c441bb40b9242e4232ec197c063e431125b285c9a19051926253e0527030fc4bf60a8f463fa297c4cd60b9242dd09850219489f302ef0a078713a8c211b1e261446d51f758495a2e4d0c828c1712f42324c4a7c25fb131fa17500ef08eff478329851130e052105ff816e8172487124713a36281b1e0e360729836a8181422e8445fa30bc110c094b0270a50e40d148766466b023580d2227fe17268641518406248172485c8473903aac0fb80f4a47b903ed81f5c9442432b08bb5194e052105ff82a3d1b6e863e42950297c1b0e0bd204c3831b91b4c0b36045fa249c110c076c4270a34491a2686680669819e80d780d2f09001f938200a24ad172684c00260820580ba80bae03bf2981042de0a8f42502297c1b6e90a149f90641460b814f80cac0b924388a361c0dd8071c291f040145c9a305c16de0c3e05c921c491c4ea30846c50363c102c05d406cf038d81ca60daa060508ba0a45c24ad0c82864c453309760547c24ad0c82a53212c501931195e0a660547a14804b34a5ca12e7a1c491c4e8d8a06c781bd81b540a5344a788bf8495a2e490b90895202e024e08200a24ad172686414a3c014980940911806dba1b7128e208bf46c383628161406ce070d01c441bb40b9242e422d9c197c25ae05bba8611098004c109dd040145c9a2db811368816020c020cc0b228c2f062502ecd40b60fbb43ee03dc81f6c11df07d72331c17fe4cca0802892b477583c7d46100b9242e42254816fc1118045f222fd08a8081e441988280a44c10050c828c9a129f01e0446100b9245b78195845da8ca702dd02a3d1b6e852a052f8361c13e606ce06d3022fd110c089b440f81060106608320505050e44ad424e144f3a56882f702b7c8efc19014a9c852107e9a331c4abc8614077323f6d130e85ae198e0f9612ac83de80fd88dae0c340c7646b9a1ae919a60cd60689835a8280e236b44c39424820023d4c1ea40f4607ab23a6c0f480e6703d123d2d0ed08cc70fc5a2ffc10bc12200813092b45b902e490e228e2746c38363c1b6e0daa045f222fd1154484e08028b934320a26dc4a44a4db4294025fc098204c2123e0937d140e8ca6065384470272419050c98a4c8453302c2c151e8a4b121923bdc49661de21b1404c0026082eb81bb40e3a291f04014495a2e4d0c82948112310938549c8a4f346498936d0a50097f0260820580ba80bae03bf285bc151e8a5f123b81905172485c845b90329c156c063e4a44a2ccc6374100517268641432622998151e8a4f088c022fd42e684e202600175048aa0c4f0c7d0eeb078fa8c20c494937c3c8c9080250493210a5024db526b077e9184085cd17248da6482522ed8200a2e4d182e081602ea02eb8189c0bea056fa2ad916e411a445c924224729c2e4d0c828c170326291bc14cc0a8f452784460117c88bf50b9a812008a8089a02ea02eb80efc8ab605f502b1856dc100517268c17121ca25fc098004c1026103be80f10078a040d01750175c077e4775a3c1916ae10424363036cc1bd40dfe0380838cc0e420e47027a092181e2e8bea0663817c815be8ade5200a2b1928728927458d81668214a14811231091f1237c1905199c14811231091f00c98a46f0533091541434916e1256852805b7885bc1724871143892361c1b140db706eb01281112e271e1256864143262299816fc0a8f42e42293c0e22911806c3822f91b6e84161c96872846c3836481b4c0711036f1038856305225154e244e031f231b90c828a66065d032ec09dc85c8485086ec8495a305c187c0b1a05c921c450e248e2746c3836281b1e0db706eb038d81b540c07045f222fd09c888aa04a784a0920504018483690ca16ae0b5b1fbd076c45ab876e8495a190520849481120c01b180c988d8b053308c20151e8b9242e4225480b8011180250285cc1b6e8a5346c38deb85ef0315831d43ebd16ae1f9248183eca208486c606c588c201724a2ed45b7836dd0f248d8706d321ad9121874890da02d5c3f54392d1c9c872846c381b181b240da606c581b7907e4190145a8236b432103268148c0c32063b235c91ae686ba46bba19a019a60cd6066d0333c0cf40d0e066f0344c0d20069a06a5835fc0d3006a206b5033cc454a23d2032023ffc1db68f37473b04800467489b311e2047c015fc10550308a17f0193e0bc6477f04004495217f826648b6a076da39d82400233a424e28a2c123688d3042f040985ff01381137c898f08560448890008ce914f6852a11c608ea8474690064725a39390e508d870363036481b4c0d8b036f022fd45eea0fc444d0eeb8200a2e4d152c0a9707c923e6916ae522617268c1711caa8b61470e86c602ea01df91e0c8701071982fa8154e0b5715bf0eff07d721e411f7c8b570a40886b5151e8a4f43570400446b027fd162c84110aa50b93516c21b181b16071610c222ecd1b4c8da746d52361c1b140d8f070301bd81c1406fa02b882a3d46da0af642bd22db81536055408d687d8844d01130529c8bc81e6ea3020803024ad0c80864147ff83b6d0eb0078107cb839d8466a86680667819e80d7822a74900032490d748d7746578335819b4064c46b5033cc467491f0116a818410c1c8afe45ff81e450a50216f100c085cd1b4c8daa46c38363c1b6e0e27025021285173c100125b0891e50bca234ca4ec19051ffe0cee069701ac41ace0d72063b218e9185e061a061981f9145aa06104307217f0461c064c45b788c6015fc860042908496823fa11f009000863853dc2be817fe0faf43c8a2d5c0a5021ad46572369d1b14394e18ac0fca45a902df8435e05c84388a389d1b0e0d8f06db836a907e4392d1c9c872846c381b181b240da606c581b780f020f9741f90eff03e520fc855382db857941c445c941a850d448668066b01ae9153c24ad0c8285ba032b085bc250429490d3424a90c808641433d01af00d82049c4649214b8195e0c52065ba19310b7805ba171f06d410842113045fc48cc32048b18459c22d01db7098b08130758100213e58200224a910fc087f115aa19a01ae40c0e24cd0a460619031d91ae48d73435d219a019a60cd6033d034680d2006981152839d8455e3b6e0b68194a0c808d16035e03249181e0a5b13ad092a4900029ed14ac0a5a027c0127108d013fa0c8086bc244d0400449521184118c13fa18eca10109fd094e107508bf835d233580d000698452b0e2a46c38e32828a063a8a9a06408495219011ffe051c024c0126812e47f3212548640451d04f884952255891ec33cd24148cda05e3835dc31d43ffc0ae816da43a88f9644f318eb09b1218446d3a46851b140b7302262126911b831d91ae48d73435d235d91aee86680669833580cd80cda033d034581a3406bc036081a400d300d6a0685833cc44c284f4280f0400449521901133c223f1121813e009e82215443f021fc0e6007381106a27ed42d620f0053501cf11924902f4437010b01ce4858205ab881501ccc8bca02f322038200224a908c2046212370a72111d287a01d3c8a2e1d3704f80900227ed106c1001125484f4110fa118408c408c603af088ac1d368a2e04cf0e9e8320230c843c809fa45390246d19dc8cf34334033680d780d77244d040044cf08861280ea1f346b5220f8977c882c441a885643f21002080085e6092d0267c0c74840946bb2219c976c1cd1145c399e08008c3210ee840bd107c0867092d039d8204c29ed196e852102de01cc943ac172243a019020b908b9245bf9b2886b9235d90cd0066c06678342d0f5410010e82140746b3a35a90cd00cd606678342808128867205f0400449521184118c27ea0c808d1f4348219a019a606bc06b9922683202341d1a168668033601af01aec489a291886b618ae18ea438c84f4026b244b8a03c34690d1c8668066b035c81af6489a094085c848508db7827a04d68320213d009ac8d0746852342d0cd00cd6033601af01ad40d76063b218e927a88640464d82f1c30742d4816a61f620c828e4b072b215f900722dfc97b440ed24f285ce1b54911846c782dbc8cec36a90b9c16e8657419051be60e4e10a20a8f86ef037a813e4286a0c988a67151f112a0df10640433d219f10cd00cda06b3835c81afc12170c2121430c8109df44eda17b0304c24a925fa091e44ad049c8255049c8495a451409408532089ca08c90bf84018320234580d7883b60d78324a117c88bf422a13e9835e24b64308483c435e424a91ae492d84334011a0ea94342826b41005117ca048022a081e8299022a8151ea088117d061a046b21038320219e90cf88668066d035c81afc0c76431d218610af419803264314c6494334c677c19013fe084d64683a1a110cd00cd3068b01af01a2620ec064921490fce419050db08db346c381b180dc40e4b06f9825a9151e85c00294064c86b3835c80c228c9b18ed0e4e0a1590cd8495a36191b168d87036301be0219a8952151f06404683a34291a168668066b019b00d780d6a06bb018410c228c76431d219608f8c36fc4a9c24ad0c8289520529051985c741b186dd41005151e8a4b026d0277d085013ba119c08de0777a1451082410050c828b5610070207908dc04945023a1b6120c285ba06c382df8af5c24ad0da80dba291d08aa0941061a063b227f91ae68cd30d21040144298213c27841005125688be445fa1150115450ce080288be445fa213c0830207a0cd0347e0a280c32052309fb86492303c849c226845fc36a927ec2e4a08028927424a21204812c12d01256864142588299c124e86d846d9a361c0d8c0e4b07130193116de2e3a1ad4a0c6466b0314ca1d410011ace8d6a435b219a019ac0cda0667819e80d380ce7417b05de1767064046b3a35a90cd00cd6035e01ae82370324a281a22be0812908d0a0682b4d084422be1ae491e50d750a260316063a82b88af6884b0313c865410051256a09f4375237591b0e0d8a06fd836c80e00071202e422dfc09640492441b02b6940b62b1a0802a06e04db0816040f4207346c3838a840fe04e444e3a20cd041c24ad225286c606d98249d096404b102e422a3d0e288d921bed06fa46c78daa82588a8f85158289c7ab42e4d15bea05b02ee0bb38200a2e4d13240837102d8bb38495a1c050e0486c606c7838980db481c2125686d8038881249096417220802892b4320a1ba11ba68d8706c781b600e220e4f02e422e49096405c002492193108340418065504e685c9a2b6917a62b7e407a10061aec31da0fb085a01f650c0f13ad092b46c32362d1b0e06c6036c01c441b7404944e6b8b9282f00c07822508bf824a2456c866c10050b5c04944493a1721106c091242cd0ada820c010684e3c100512568641460b88060103c844a045fa36991b4e8d8706c5036dc0dd0202246eb038d8094089b606498271d1396846e04c904a14603c24ad0c828db70725850dc0940864c445fa11b80b744a6212568d8646c5a361c0d8c0da606dd022fd112e1282400619021256864146c5a4bd90d8c0b7e06dd03938219a942b09411484080109af4683a34291a169ff44334033580cd80a5b035e035a81aec0c92463b2326c9e8c341d0cd07e620800886a3ce509ee1dd509ee1e4d063a46b9219a01a340d2604f78a1284f707328200a24ad39c0081e423806675092886d846d92361c1b140db7037701bc40e3c04a044f9814110b7005ba05032264c625c100112548462046306e64284424a90c808a3707c72331c53dc100110b6043208130c6f0cc701158fc0c27cc50341b611b668db646c381b181b240e2a0725838981c94624a0800892a4667819e82e1e102617fe13820be0061045e509af86ffa1c050e048d8703630363c1c540e4b071301c90c49423c814ae142217cc15a20cf486680683817c026c42ff84df42298094422ba37300d0e068b026c8181c274e1af652aa295429ee1254866e0338834b8115c8a7b44a3889284cf1bec845308ae82fc0c1e85c9a1b21397a8d9202fa02f9c1c5c2ece12569f720547a4ca40df086fa46c38363c1b6e0daa025025cdd125694f144a588bf8279077813cf08a2a0433821b810bc1f5e425e01cc00e940ef3477b83be80f10078a027b027b81ddc9eba1dd704004f95225e812f604be04bf0397c1d26077a078783c4c1de48efb427b027b816b60776477527ac114ac1c4d077f22ffc3e7c8668068907ce91af48cd303380345c1a4e7cee19be0d16069307cac96e424a90c8089bf44df222380a480c9246078274d1a2e868c46698335819ec06943da108f20a110400449527a103e0a1ee9421f021f810fe093703a081cd10be00e72427b027b816b60e66439927ac114ac04cc04e9271341a2c8d17439d219a019a60bff0683834481af404e0426b252a81314121225170400449521188118c093603af03a791d5684f604f702d6c0e988e964f582295809981c4d028423ab91a4c8d2745ff819a019a60d6706bd017c029544f4608009ed107b303d5c1eb40f5b4204a13d813dc0b5b0667a19a91e5e8f1a4f58219a019ac1c4d06b3835ec0f5c94aa02f802ffc9e8c2e6cf67c49e82844100108128ccf4669219a919ae86680669833580cd80d1203508359c0ce00d170693833dc1a1e0d7b068f07ae0f58c295809986b8e12548640428e028ec0934181d426612dc84f79ea08200a24ad103c8d8646c5a36391b0e06c606c781b900de00dba06ef8128113e609ee3bbf1e8c0d6206fb9136605f00f46a29a814dc052c052b824a90c808fff06492127117fc061142702223857f42678d71c190114ac04cc0284223c8373e8bf20d7189b28200217400e88076103da26b1508128a560266033493a068cd31a4f04014f2c879a83ce01e714f318ee6821804098f341e668200a3b2d09ec0b5e0e7006be040f410053cc61cba08029e630e9104014f3023b4d16bc1ce00f08081e8f2ea3d690a2278fe3cb685113c790ed24f089cef8200a24ad1726864144bf813080ecc8b5e0aed012811b6e86dc436f2361c1b140d92036c01bc00e220dae03940249d140e85c84489230fca33478f139d684f6363104014495a7848103c9ccf0e73236190d888d8b46c72273814ac04cc06c3836280d8c0d8f06d301b900de007220368836e81bbe04a044f987855130c04d64683a19a01a340d260efb227bc10d40a124aea818a0e7b424ad140c894b281d081f3c1d0b5e0c42a67b0ccec13d83c161af8379d04004266077e916bc05aa0aeaa5f711dbc8be6021802b2c08128cd246070334c18bc06b0179f092b4e26877c83bc4128208008ccf0da2a1078204c36dd1b7486de46c381b181b2406d8038881c880e2c07280c42862480ed88eda457d17dc8a7682f18a79c72d0eedc24ad219a94e904a71cf08eec228a80a2273be0802892b4d8e874c93b660e9e07ab83bcc103c84f606c32362d1b1c86c84797a361c0d8c0d8f06c901b900de007110391036e81c9c0ddf071706248094089f30ea8a3d6d09420b3e02d502f9830301ec212549ac20ea4876550e940efa03c401e2809ec09ee077723bad14ac04cc0df62131013568d074685219a019ac067a035e06d150d3012000a55023c814f68a47093904014495a20791b0c8d8b46c721b211b0e06c606c7836480dc806f0038881c881b740e4e06ef838b8312404a044f9871d409421d764d62a1f7114ac04cc05f307140e81c7545167c05f00eb7a6b0d14ac04cc3ab104004e3b22678135e9d584683a1a111a168a6a029b029580cd00cd3033606b1037dc8d0e0689833c8098809b3026f2209848fc24a9135e9b7a4683a23c80cd0067a0939092b45c9a72f5219a894e05032177813dc132a0802892a4495a19010c82851c051d03bdc303a881e42660362d373206c60284236e81c9c08f7025021ef90b5412f64d9390cd849521901399e1a960e73273bd35840a560266026bd1a0e8668066f819e81a2c0d1a06930740c3a388a3a051d81268d9e424ad36f488ef0e8a21d9916bc09274aed1a0a8200a24ad103c8d8646c5a36391b0e06c606c781b900de0072206dd0377c094089f302509d008320230980c28284a125489ef0dbd228490c501cf645af016a81dbc88fa0939092b4866a18f9129c062104f701328503410051de61ce81da51ac239ad0401477d03b59103c8b5e39c104014de722d7839c0081e427b0eee8495a36191b168d87036301b601b7410cd424a225382504190114ac04cc0e5aa26bd184c061434e704014495a17b817cc15d50e5e820792bb404a046dba1b791b0e0d92038881c880e500b924a2105c886c32362d25ec8d87036301c881c9c1442219b1bc8080104014495224ad102c081f0e27a1bc10de286f246c3836280d8c0db707150392c1b640712072301b80094098850c490128411cc1c88039703b981da49bce476983b581d96074803b62144414ac04cc0de6a2f9836f48afa097c2427008f8127214541b1d0e3a86d0438e61c7603da03d6d09ec09ee0a1b83cbd12a68b6705b9816e00f5c9c681ebf1ac238cf1a9645f30eab87d306b0d0f9089ee0a1b8254d16ce0b7302dc03e4d0f988b4a36cb1c590d6206b1437dc899e0df6229a80a6c052c052b813d80f348be60e0289af83202295809981bec4613018500fb88a1245f304fcc69346e54376a7132112c706e38841b1d0e2023ab9352c84f6044b02f9838368b5b1d570a2a02889bde8e1f26b08779470b11f4c0f5a47c9a6b0d09ec0a5602660225838368b5e05ad816a81dac87c847cda2f9811ee6dea37c69c1007b301ed00f5c84f604f7022581e5e8f1a4e0d0706d167c05ac02d503d7d32201ec2376e6676125685ee05f303d6d16b60aaa0ccea2b7d16e6112a1bff1bea0d6206b1437dc899e0df6229a80a6c052c052b86e590800892a43202341d0d088d0b43340334c0cd80ccf033d034380d780d13067901025093889b30649211e817fc048c425104e0827b027b83c6410010be068ee14ac04cc0da121901184c06140dcc8a128deca6f7937b48ee64dee07e2876921eb916bc089623390a56379b092b4de722d78310a999d436c2361c1b6e04a045b9813d879b413d8767c1001139c04cc0ddea2f98238889af4dbd233581a0e868c03340333c08128420060709d78aea8667533d81885076d2225816e611a1310d092a43202147014740a3b073581d400ef407b6024d03d5d0f74981d444b0144409981b99028426e7d08f40ed345af119c82002102519a48cd303380345c96e434990cd00d0702f809af82b906784333a8b670d09868c936741a09451506c74368204f604f706de035861ac40d6283cbd0eec074c02f81a538667a19a90cd00cd60677033dc920426bd255a6d16080086404db2a17400ba20c26030a01d840f688a560266028491a4c8d2743340334c19dc0cd2067b1a168db1a17c0d4b46d1c1ecc0ef207ad03c6917fe05f008e226d5919ac0536067b833ecd65c1001125494a80d7784711302414aa0204a335819ee06980900029ed123c8a4724771ac205cd9b42868d0349813de14220be068fa0ea0077a03db03d5d3664607625b893e80a111b2c473581d400ef407b607aba60750a2204cc02f80471119ac068c060712d28d7886c9809ec1af81d9f04a045bf142b84e706c60363885110d8e86c7836369a070e911a071dcd05f035151af81da51ac2052b01330d8bc6be076b41001361c85f004d7a341d0cd00ccf068d03498d01417c0d86419a06a9410011ffe09af4683a342d0d0c8668033603368199e0d1a069301aa81a76040944f7816a121520afa02a705688c42a1b611b668d87036301b40286e503e12260b4a359b06404667a19a90cd00cd606970359c19ee0d7b0900052a8c23c2458509c100108128ccf4669219a919ae86680669833580cd80d2e0693833dc1af60d1e0900052a813de0a7b42842291c11e4423e145405f03561092a453502968093888d20447094a827b07a0827b0f3e827b0f338200224a912f4097b025f025f8101409ab427b0341d0eec8668052b0337c1a2c0d2604e926a5c96e4100112549a8a0d4b06a2d12f4097b025f025f81de484d8427b027b81a0e8776477525a450cd00a560447019e81a2c0d2604e921271095814220800892a4231023181d3c84f603a62133014ac09af48d5050885cd9a7e8200224a910fc087f039a213d81ccc84cc052b026bd2048920d1a0f0640427b027b834e48c26030a01ed10f4084cc052b026bd2354284a34de8f664d1f0f3e84952190134a60f2f478d2471129500bff066b052a819ee0698069f035a80d80060e4308a4800181e0c9242b8014900ca48a7b4587829682628888e09391a3e03c622ffc133c040044d7a341d1a148668066b0333c1a340d26035e035a8081289ef0a550183908f40bc70a150400426602958135e8d0743340333c1a340d260204a27bc08f414220c8099ec03c103de81d660fdb03e601cf00fd80f5f4c428144409ec09ee03b721e710f248a5605ff817c0295011c44a550335819ee069806b504800c23c4800123c847a0813092b4475018880b700a0b42502264c1b7486c62195112a0db11a064769a67b0c42c67b0310a0ecb02f819ff84f78102511f6142233d8188503b883b581dcc072e03a403b4909ec09ee028883b3d1d9c94a808e222ffc29540cd606b513d18495a1b611b668d87036301b401b6e06d40250212a0c49c27b876742cf816bc0b5b02d6016a833a415d5476981dc41dcc076e457d027b81d9c8be62e0d05f0339f08f6023d07b085150673133463dca338419c3478783c4c1df6878244f702be82e0c3baa335066ee0fa00fa603e621f2113dc0afa0b830f1e8495266bc0fb08fdb039e01fb00fd48afa027b064750f388496303119a643a081d101ce489ee057d05c1839943aad15f45f1e334604f604f719a2857d194683ee03ed81f648f1f4c88879a8495a4335172486c60388a1c491bbc0d8706c5027cc1b6e0dbf0a188128111cc254e0802892b4c3d012811b6e86dc46dd21b791b0e0d8a0363036481b4c06d8037801be01c340711071781c880da20dae06e701bd01c3e0d8b038b01ca0151e84f20c4182079103e18850c490642817248b3e02d6016a81f5e991505f3065601da60771077301db909ec09ee0767262601db48afa2e0d0a2a03c0013d81e6e87e4473b03ddc1f2c182e08e2240082400182e0200264b0123e88d20bff8fca8200224a92fc684960497024bc0930096e0c9c064d112f40782426c22348c75c1001152407cc4c99856a827b1932846914938200264991fb687a044690247d19dc8cf24334019b0199e0d0b238319190c8ea2348123e8cf24336034e8302417481e7507ea43ce24be111ec47b20fe28f3e4ba3223d897c462592fb217dd057d17e082f80471119ac0cf7090006048292a603631cc864142b9063c519260c3f0655013d8320018e90b910b9342d50122031f20c7b450f217a84d3c100517268c67031e02ecd13260a0b441b05e28320a193116ee86320311016b031f4247d2924342e2e0018fa168c0b4a0fd518960c4ba19010c828be60c5c817210b7814424c608193119340c3f05b9018f90fc207e207c983bf81db487ba075701ce80c500a2a027b027b81e6c87904a5404711181c14aa06492335814b606c2196f0b93431902df80c7c84880310828790bd42ece167c05ac02d50190109ec09ee0c4c03cd90fc207e207dfa3ef91f260efe076d21ee81d5c073a03c822ddd14540c9a0a540471129540c92466b0296c19ee06980900029ed148e6036112c503a31103eba31140fae444b013d8a0742e4d16b60b9242e42510917ce05f4176706211767086e076d213d8112c149c11770b5e023804948200a2e4d0c82897f026001308140e8a1a461f954b825085c2109e80b3e05af02d6c0b5805aa0bf4260dd30da87664437077e8c070619c30d2181b0f350afa30530d871b7d040043202611115f407dc07db03dc81ce407c8077d83aac0ed8885e0433828a82e6e908f4204a27b812d60a5a0667a19a91e3e8668066b02ffc1a5c0d6706bd852a80be00a7b4307214908f6c10011ffe0edb44370217810ce0e7203e403bec1d560afe4204a4930350c5f9d15f40be6076da28a81f949829473b060690800892a4230811883024123a08028b934c0fa130009840eff47772587909ec044c26171737427b0f37877b81e6109ec5cde1eee0a2a0495260482e3c867a43340341cc07c33c90cd80d0b04cd89af82bf0faf8bfe24ab0bffc10010c808fff047b01228081285510569216501624858a432705b6848f2247d11e6524612548640433d01af00d82049c4900052a811e60a5a048f219e119ac0698053da149019248b7a06078316865bc5f8c178c55ae10bc086702f812f88be925f642fba086e077303b2cbee421b876b45f6910dc1d2217cc5f6210dc3b4e10dc0766039705cdd09ec14441d9f092a4b9805f1c2f7c8937039801d101cf69737427b05ed87334100112548461023101d211d6c8be6051505c4c24745ec80ecc0ede476983b982e6e84f60767a2f982e208d3648f2869c8bcea10011dee07b60b9ba27b809ec0f1b43cc22f9814541715469b234ed0cd00cda066781a18211404d8426204098bc1214e82400867a467ba19a019ac0d360bc585d2017be0784084e05cdd09ec3cea0c808bef02fc0c1f82e801e281fb69737427b01e8117cc11c442a8856a8200224a90c80976142e803098184e078a064503f6d1fcc9737427b01e8117cc0a2a0ba80471119ac0cf7067f8357809388a5a04798247919dc86680667835382e36040948438b2e8200224a92e9c078407cd81fa92e6e84f6079d22f981454109f084e012712ea00409423c173f823501544a4a424a92e8e049c433d219a01a6c0bdf2e2108f32e81064045f7817e017cc0a2a08ec0c1e85ef828a8123c8cf243360342c1a7409af45e70ad38547a1be10df48d8706c7850dc1b5422fe0800892a44bd025ec1cbe0e9303bd03b2d1e0e8be60515026b91a0e8d0b4334019b00cf40cf2024e2480011e6247a1254867a06a7012710958095e0b2d17100f7d055108130cf24336034e80ab82b4e113c12720ce28ce74334033680d7806b62c0b161347cb96fd82a7052810ad494aa49170d368334067a831a0b868326216e8b24424ad172686414b2385b2116e604a802dd016e0129c05c40b680595c2c0886c6072701cb00c9886604b70212510db08db646c3836481c540e4a05d9a454863f42e4d2db20bb347152361c1c6407222d650b9348a902f5c18fc872246c3838381c2c161b2aeb040145c9a1300098415da4a78a244c2c3e1bc208028b934320a5abd12fe04c0026102eb82bb489130b0c21b181c9c161e46c381bc01c6407220503a30fc0c988632063f2305c0b042fae080296a74391239191b0e0d8a06c3036fcb4941005172686414b27a30fc0c441657063f259c10d8c06e0071303938171c864c45bf05a0417668e2e46c901b202ce2207a0800897a025f03b2d1dd48efe451502ffc09ac89bf43422334c689c26bd1924922e1a0f12d90cf5040145c9a17a82ce2081e46c321b111b0e0d8a036c036b80de80a1a450f214040928122211cc596208028b934320a362c1b5e0dea070781c300e2c102b040f21610176688e602f502f4c143c8488459ba2df80c988e4b46c3836f81126254e1726864143190319c0c988bb3472721b1838b443290c7c86c60319018d00e200e2605c30b8e85c9a17480ba806210b1f818f90c6416012c6d04014391239191b0e0d8a06c301bc4103c88e62c0f040145c9a190518fe909602ef05898103c88e60505a1bc10de48d8703630392c0e544c860c828d8646c5a361c0d8c0e520727132186c38379c29ec8634143505b802e20161059bc36bc1bd4050c450d218d02444100512568b934af521300098414cd4aed22c98122653ee290e4336103c899314170478123d14aa0c230b93438b056ec5d9c2e4d0c8285ba03262392d1c9c8d87036301bc00e44071605d9a1884a9441b1872741905219a8b92436301c4521948d87061f8392c326410051f2e14ed0a74853cd18ce15e10ae20574c866c237809289439436c213d81b0e143728250766446f0125129e290881b650b5e05ad876c83630362c103c88e604498254d1b7c8dbf46c3836280da00db706d3837c8ad44361c6fbc24ad16e604a802dd016e0129c15a60adda1b18ad64100517268d8b06cb037a81bf40e4708652207918fc85ea05f38286915660500083906d2036a036e81be608bb4a4308ab8200a2d6c0b540b870abaa361c1b260da606fb81c88117688bf4559813d82b2a041c0a9a881e85c9a19052b0c064c4393239391b1406c606d701bd02b0084880280028790bd431ee2afa0c7b4280056010d8c06d211570daf06f50122050dc2e4d0bd41152439621b181b5e0dea02440a1e85c9a19050dac0de707258395809100a1e4326217b033041005172686414a8222d6c0b54077e0aa52361c1b0c06d603730379c1c540e4b0a1b8207909100bb344730264c0c420a0b437924ca50d8c04f603700269c12a68a1e42dd018c83264100512568b9346d3036f80de006f8039103948151e84f60a8c82ecd0c4215280a988282d11cc094b040f222ed292e1b121a2c06bc080e0c928200a2e4d0c82899302ef01780103c8c7b4657151d8200a24ad1726864142dd025381416899302ef0207918f68d8b431901b181c9c1932080286414715a1c591c5c8d8a0363036481b5c0dce037a039380d90048804d382079143c88e60449818c82856254e0802892b45c9a53b429e684c0026105335164c14f646c381bc00e22104929e306d606f38122028642e4d29d22ece08028b9344bf8130850341c59297a86c6027b10428200a2e4d0c4214d646c383618286e081e44730264c141686f146f3236281b1e0e4606cb831fd1776107212568b93437801c440e440b92463fa25380bbc282e0802892b45c9a25fc098004c203c2218d014348de746f52361c0d8c06f00866a2538503424ad1c548e2b438b2361c1b1406c606d301b44219a84a8281d092b4320a128112ce05c0045da193116e4226e0c80866220fb06bc46bda19a019ac0d0708e22131026c419a0360c2be817fe054e25bf047808131499125708d20479849c825021b711b1406d1115708d2123f056a48ed091f83360cf2847b011a8847c182427741281115422fa27ec36aa113622fe08982bce20848ada43630701827b050a445f4219c10bc125a081306f8437d237d91b0e0d8f06c9036dc1b5407142071092b449d022a8117c8daa488c2363ca1e419051b6e86de46c3836480df00711039402a3d0b908a4e05bf064c8495a2d7828a61447460b81b611b6686da46db241851b0e06c606c7836481c9610cd438d03928a244305c1b6e86de46c3836480e220e32039101ca00b908b9245f59442824a2249d11bc50aa0860086a25f10641463fa31f9194e0cbb0c99094a093906fa05270a8f835d063a824a2456c8214100512568d8606db8207911261282080286c403788207910640418140d05ba0c9904820941092b44550297c09408526151f092a4320228ec202c3c6e0ab82f3e19ac1a2a1256864142d8016c41f3c07b143d421719145e10ee205705ae05ad07d88815a1b180da406d4045588bb8495225bc096c12720db08d871bcf1061124f064045f7817e03074263826c43ffc0c748d724334035181a9c0d5b0583a16f8597c16e0250444c4308c2d5c0aac2b6a1b1e389e16e64686179c49c20cd00d07135f04014725a39391b0e06c606d30362c117e8896103d040044230108081244f1d1cec4f86172490a20c991200433d219f10cd00cda06b3835c81afc063a463b2190127a28bef23e50c52192505c845bf84a08607060e8495a19050a6005310250219310dbc8d920e510d871c9705ce05cd84eec278405cc276904004495221f810fe07410607046e8933410011254864045f784ed110fc087f24d90400490582479123e9394446781728181c125a0204a2118108e0420096423148272e93a0433403458273813aa0c808d72063b2326c97ec19011a1c06bc04d922ff8649418391ad48cd623890400432024d8927001381099004aa41924933f498ca2098105413460687026c9181c04e143072412c689c4a7c91b4190126ea865004dd048311a1c86680695835c8149484fc18ed092a432024c8026bc8668033d034381a2c06c1024e226c9181c0a5a02560256c17fc09d746492179865bc4d1d26b0132009a4019011a5c0d72053da31d914b647c608008640432804d150cd00d6e06b9031d909f80bb6061da303808d4125a093321080204c19a09a2c4d150cd048ea1254867a068b01271181c0a5a24490c7646b9235cd0d7486680669833580cf40d7f034c049d453dc32490bfc2a9a0c808c7646b9235cd0cd00cd3035e035fc0ca4324a0de086f146c3836281b6e0e4b06f9041a893c432b8326424a90d788d7e4334033681a5c067c26070640430c032781864130a11b70fff033901a800d440d6a02bb0183909d008ae15fd1291117f092a433a233a90cd00cd3033d034bc09388a5a14f706404328829180b10236e19dc0d6e048fa234808d030ee0800909f08130d8646c5a361c0d8c07110727105b89170c92866b0342826c419b01a1613620b2492b14709241288354336835b416087d7c3ffc3f343ffc1ce485820e810afa05fd815a92260184608e8128208a2274a090c0530143d06681acf0d7246bba19a019b4067a067992ca8495219010a380a3b13a70668033d120088fe848282400247e237218460c748bcf46b9219a06afc1005219a86c606c582079112c08bf46d3236a91b0e0d8f07258389c865c1b111b1436ba1b0e0d8a0703038288d9443350b2486c60e150d8b103d06681a0f066819dd0c0e05e709d3852d8303c0c1c8d6746b5a19a00cd8067a06990480053dc1901193c0524063b226c91ae486681a1d095346d3a36286dfc1281151e90f01b6f0c3219250d871b4d0fff06a581ab00b6c2c4a0ae22bca0c80868206bd032490a480a460991092b44f702268117e8da646d3a361c1b140db706df849dc250423c824e41b186c5c4018547c2dcc4a9c2a98569424a914b40a6a024e22518329424a909d489d3425704518607049991ae48668068b0266c275419010c748c7642f30314809d48d16468ba19a019a6123a46bd11f183202333d0cd48668066b035c824748d7b23e90640430901d8418ec91f046b9219a0667c4909178e063a46b9235dd0cd00cda033d033cc920447f424141200123d0c9246290cb784ad0a7b8204a11e024e4359c1ae4060e45e3863a8320248b40c1c8bc70303018e919248d72433406bc83202359d1ad48668066b01af00d740c924629063a825609d68204a23cc119e12720c808ccf4335219a019ac0d6706b9035ec0c1c863a432c0c928649233686bf411302504296c181e060e44eb2359d0cd0345a137426ca181c06404677219e119e68668066b033680d780d6a06bb91f58495225b812d612720c80867a433e219a019b40d6706b9035f80c1c863a463b231481936324a0800885f021a040986078c928495241d40938896e048f233b90cf08668066b01af01ad4424a17268bbf23930be602f90fbb8200221680862102619e4866c1a75091e48d70d6a8200a2e4d15540554040f22ecd10a6042a056f217a009e084f144f584da82f08cae83340333c204c264c1324294e0800866a068504228204c19c519ce8668066d01af00d6c424a0c1c912d0d75061818ed04004335019e0081288f6091d057115e70b93456fa17708964335833c4235858b43d790c583f2a2350341e234e35ce0cd0349a19a6352e0c828c1721410c06195d0cd6068509af86d5244611b1e0b7207138b928200a462116e610cd45c921b180e248e2746c5836cc1b140d8f06df836a812a6846e040f210e01176884f124f04014495a441d09ec117c421c010e8103c8d8b48ad01b181b7412821256916f083081721124e87114713a361c1b1e0db706d501281096022ee0802892b48b0812811b6e86dc46c3836281b4c06d80368822ed124e884f1157092b44b3812c811768927436a21b186d9c19051b0c8d8b46c381b180e220e4e087610cd85c9a2f480bd01982080285c84388a389d1b0e0d8f0371036a812d4884b117d064146dba1b791b0e0d92037c01c440e500a8f45c92172116e443e2125684b4087ba2a3d16e40df645c92364838a42b4d1ad48cd60d390d0a466b0d6a82b8857a86670fd3882504a08495a19051b740df3071303938219a84a042e4212d00b800a8f432b064c85c9242246eb41b181be62a3e1256864146d3236a91b0e0d8f06db8392c1c4e04a04326217002e4426bd1a768cda0d0d0b9248530af38495a190521de0b9242e422dc821ee04a046dba1b791b0e0d92037c01ca0151e8cbf0c99092b4320a17000968064c4547a392d1b0e1be221c624ae0d8c389a21d224ae0b908b7202e0064c836a036e81c4c045e42502259c2e441c451c4e871446c38363c1b240db706d5037d80940845e44b30a8f8495a4019214a8e4b43942361c1b240da6036f0431022f438981c9c100617250b93438b0391c1766863e45e90c7f84b384a082c087de86670100517268b924388a1c491c4c8d8706c501b181c540e130723831fd0c7c8bd205d9a2a5815342c7a12548a7b44ad048c84952251c0948194a080084240423850888448e0a8547040190b8c8e4b46c387118653060483202333d213241f20c80867a483aa19a017de05f820610b9342ee02ef863fc296c4e9c414c8414241814ce25aa08009005125504004217104d82b80aeb84cd09af86c5071286c506f1820023ffc1574084705bd895f860701901183c861045f78331864941901199e866a4334033581ace0d7b20dd0640433d219f10cd00cda06b3835f820a60c92466303038308424ad12e604ba0941092a482c8640825b01140457c25bc110e11620db08db346c381b181c960e26080305c883100bb38647849c849521901126c324a198c0bfa0c230662060786108493a125109080471103d0866081306681a9d0cd30d690d871b6f094e17250d870363036181b66081e4242092787270401881dc10051b160db3040f2241c493c1b501b740e26045fa22f9125685c845c92259c095012821b0e361a1ace307a145605f209b10a4602880a7b8200a362c1b660927424a2241c08e0207a13cc274a0c8089e7080d01484192484de44d9a296c181e275e17fc052409c304a04453881e84f384de8495a19051b7406e006f983938200c0a8f4299029980940864c444b823780b74254e200219060812849c43352335867bc33280ccc1932

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20078 24173 == neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20078 24173 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 103, 113, 145, 168, 193, 206] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 103/2=51 by decide, show 103%2=1 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (50, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 50 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103
